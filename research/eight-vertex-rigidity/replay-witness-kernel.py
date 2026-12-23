"""Check all relabeling rows in kernel-reduced Lean shards."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from itertools import batched
import os
from pathlib import Path
import subprocess
from time import monotonic

root = Path.cwd()
module_dir = root / "eight-witness-kernel"
module_dir.mkdir(exist_ok=True)
source = root / "eight-extension-witnesses.tsv"
lean = os.environ["WITNESS_LEAN_EXECUTABLE"]
expected_rows = 133_632
shard_size = 1024


def render(index, lines):
    rows = []
    for line in lines:
        fields = tuple(map(int, line.split()))
        if len(fields) != 14:
            raise ValueError(f"expected 14 fields in shard {index}, got {len(fields)}")
        _, _, _, original, _, representative, *relabeling = fields
        vertices = ", ".join(map(str, relabeling))
        rows.append(f"  ⟨{original}, {representative}, #[{vertices}]⟩")
    values = ",\n".join(rows)
    return f"""import EightVertexWitnessCheck

namespace EightVertexRigidity

def kernelRows{index} : List Relabeling := [
{values}
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
theorem kernelRows{index}_checked :
    (kernelRows{index}).all checkRelabeling = true := by decide +kernel

#print axioms kernelRows{index}_checked

end EightVertexRigidity
"""



def verify(index, lines):
    previous = module_dir / f"KernelWitness{index:03d}.lean"
    prior_audit = f"'EightVertexRigidity.kernelRows{index}_checked' depends on axioms: [propext]"
    if (previous.is_file() and previous.read_text() == render(index, lines)
            and previous.with_suffix(".olean").is_file()
            and previous.with_suffix(".log").read_text().strip() == prior_audit):
        return len(lines)

    module = module_dir / f"KernelWitnessSmall{index:03d}.lean"
    declaration_prefix = "namespace EightVertexRigidity\n"
    declaration_tail = "\nend EightVertexRigidity"
    declarations = []
    expected = []
    for group_index, batch in enumerate(batched(lines, 64)):
        label = index * 16 + group_index
        text = render(label, batch)
        declarations.append(text.split(declaration_prefix, 1)[1].split(declaration_tail, 1)[0])
        expected.append(f"'EightVertexRigidity.kernelRows{label}_checked' depends on axioms: [propext]")
    contents = "import EightVertexWitnessCheck\n\n" + declaration_prefix + "".join(declarations) + declaration_tail + "\n"
    log = module.with_suffix(".log")
    compiled = module.with_suffix(".olean")
    if (module.is_file() and module.read_text() == contents and compiled.is_file()
            and log.is_file() and log.read_text().splitlines() == expected):
        return len(lines)
    module.write_text(contents)
    compiled.unlink(missing_ok=True)
    temporary = module.with_suffix(".partial.olean")
    temporary.unlink(missing_ok=True)
    with log.open("w") as output:
        subprocess.run(
            [lean, "--trust=0", "-DwarningAsError=true", f"--root={module_dir}",
             "-o", str(temporary), str(module)],
            stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.STDOUT, timeout=90, check=True,
        )
    if log.read_text().splitlines() != expected:
        raise RuntimeError(f"Unexpected axiom audit in {log}")
    temporary.replace(compiled)
    return len(lines)


with source.open() as stream:
    shards = list(batched(stream, shard_size))
if sum(map(len, shards)) != expected_rows:
    raise ValueError(f"Expected {expected_rows:,} rows")

start = monotonic()
checked = 0
failures = []
with ThreadPoolExecutor(max_workers=1) as pool:
    jobs = {pool.submit(verify, index, lines): index for index, lines in enumerate(shards)}
    for complete, job in enumerate(as_completed(jobs), 1):
        try:
            checked += job.result()
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            index = jobs[job]
            failures.append(index)
            print(f"Shard {index} failed, {error}", flush=True)
        if complete % 10 == 0 or complete == len(shards):
            print(f"{complete}/{len(shards)} shards finished with {checked:,} rows checked "
                  f"in {monotonic() - start:.1f}s", flush=True)

if failures:
    raise SystemExit(f"Failed shards {sorted(failures)}")
if checked != expected_rows:
    raise RuntimeError("Incomplete row coverage")
print(f"Lean verified all {checked:,} relabelings across {len(shards)} shards.", flush=True)
