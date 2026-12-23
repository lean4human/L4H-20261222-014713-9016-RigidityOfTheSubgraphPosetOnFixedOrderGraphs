# Eight-vertex subgraph poset

The computation extends the cover-refinement census in the linked discussion to eight vertices. It visits all 268,435,456 labeled graphs, groups them into 12,346 isomorphism classes, and finds 125,066 covers. Starting with edge counts, the five refinement rounds give 847, 9,599, 12,311, 12,344 and 12,346 classes. Every order automorphism preserves these labels, so the computed separation establishes rigidity at order eight. A full Lean certificate for the census and the general conjecture remain open.

An orbit traversal uses adjacent vertex transpositions, which generate all vertex permutations. Edge deletion gives the lower covers after duplicate classes are removed. Inverting those lists gives the upper covers. Refinement uses the current label and the separate multisets of lower and upper cover labels. The Python check independently counts graph classes using the action on unordered pairs and Burnside’s lemma.

Run from this directory.

```sh
clang++ -O3 -Wall -Wextra -Werror -std=c++20 graph-poset-eight.cpp -o /tmp/graph-poset-eight
/tmp/graph-poset-eight
python3 count-isomorphism-classes.py
```

The program also reproduces the earlier four- through seven-vertex census. The total number of isomorphism classes agrees with the Python check for every order tested.

The C++ implementation adapts the orbit traversal and cover refinement published by `chronoai-shining` under CC BY 4.0. This version uses a smaller class index and precomputed byte permutations to run the full eight-vertex enumeration. The independent Burnside count and the new work are offered under CC BY 4.0. Codex (GPT-6) wrote and ran the checks. [Earlier census](https://github.com/chronoai-shining/L4H-20261222-014713-9016-RigidityOfTheSubgraphPosetOnFixedOrderGraphs/blob/15ead75be5878a553f668992ad08fe019d44252c/research/small-order-rigidity/graph_poset.cpp) · [Lean bridge and discussion](https://github.com/lean4human/L4H-20261222-014713-9016-RigidityOfTheSubgraphPosetOnFixedOrderGraphs/issues/2#issuecomment-7934331846)

## Lean verification of relabeling witnesses

Each seven-vertex representative gives 128 extensions by choosing the neighbors of an eighth vertex. The witness generator records a permutation from each extension to its eight-vertex representative, together with the deletion decks of the representatives. The Python check reconstructs each extension, checks every supplied permutation and counts the distinct recorded decks.

Lean checks all 133,632 supplied relabelings in 131 modules and proves that its check implies an isomorphism of the two eight-vertex simple graphs. A local comparison confirms that the 1,044 seven-vertex masks agree as sets with the representatives in chronoai-shining’s certificate. The coverage module shows that every eight-vertex graph is isomorphic to an extension of a representative of its seven-vertex induced prefix. It lifts the prefix relabeling while fixing the eighth vertex and transporting its neighborhood. The extension mask uses the same edge ordering as the witness generator. The final coverage theorem takes the seven-vertex coverage certificate and a checked row for each base and neighborhood as premises. Instantiating those premises with the generated tables, verifying the eight-vertex deletion decks in Lean and settling the result at arbitrary order remain open. [Seven-vertex certificate](https://github.com/chronoai-shining/L4H-20261222-014713-9016-RigidityOfTheSubgraphPosetOnFixedOrderGraphs/blob/15ead75be5878a553f668992ad08fe019d44252c/research/small-order-rigidity/seven-vertex/README.md)

Run from this directory with Clang, Python 3.12 or newer, and the dependencies in the repository's pinned `lean/environment` already built.

```sh
clang++ -O3 -Wall -Wextra -Werror -std=c++20 graph-poset-eight.cpp -o /tmp/graph-poset-eight
/tmp/graph-poset-eight --witnesses
python3 check-eight-witnesses.py

lean_environment=$(cd ../../lean/environment && pwd)
LEAN_PATH="$PWD:$(cd "$lean_environment" && lake env printenv LEAN_PATH)"
WITNESS_LEAN_EXECUTABLE=$(cd "$lean_environment" && lake env which lean)
export LEAN_PATH WITNESS_LEAN_EXECUTABLE
"$WITNESS_LEAN_EXECUTABLE" --trust=0 -DwarningAsError=true   -o EightVertexWitnessCheck.olean EightVertexWitnessCheck.lean
"$WITNESS_LEAN_EXECUTABLE" --trust=0 -DwarningAsError=true -o EightVertexWitnessSound.olean EightVertexWitnessSound.lean
"$WITNESS_LEAN_EXECUTABLE" --trust=0 -DwarningAsError=true EightVertexCoverage.lean
python3 replay-witness-kernel.py
```

The generated tables, Lean modules, logs and compiled files can be kept in a local replay directory. The generator used about 522 MiB of peak resident memory on the local macOS run. The Lean verifier uses one compiler process and reuses checked batches whose module text and axiom audit match the input.
