#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Class = std::uint16_t;
constexpr Class unvisited = UINT16_MAX;
using Tables = std::array<std::array<Mask, 256>, 4>;

struct Census {
    std::vector<Class> orbit;
    std::vector<Mask> reps;
};

Census census(int n) {
    std::vector<std::pair<int, int>> edges;
    std::vector index(n, std::vector<int>(n));
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            index[a][b] = index[b][a] = static_cast<int>(edges.size());
            edges.emplace_back(a, b);
        }
    }
    std::vector<Tables> generators(n - 1);
    for (int i = 0; i + 1 < n; ++i) {
        auto swap = [i](int a) { return a == i ? i + 1 : a == i + 1 ? i : a; };
        for (std::size_t bit = 0; bit < edges.size(); ++bit) {
            const auto [a, b] = edges[bit];
            const Mask moved = Mask{1} << index[swap(a)][swap(b)];
            for (int byte = 0; byte < 256; ++byte) {
                if ((byte & (1 << (bit % 8))) != 0) generators[i][bit / 8][byte] |= moved;
            }
        }
    }

    const Mask universe = Mask{1} << edges.size();
    std::vector<Class> orbit(universe, unvisited);
    std::vector<Mask> reps;
    std::vector<Mask> queue;
    std::size_t visited = 0;
    for (Mask g = 0; g < universe; ++g) {
        if (orbit[g] != unvisited) continue;
        if (reps.size() >= unvisited) throw std::runtime_error("Class index overflow");
        const auto id = static_cast<Class>(reps.size());
        reps.push_back(g);
        orbit[g] = id;
        queue.assign(1, g);
        for (std::size_t next = 0; next < queue.size(); ++next) {
            const auto m = queue[next];
            for (const auto& table : generators) {
                const Mask image = table[0][m & 255] | table[1][(m >> 8) & 255] |
                    table[2][(m >> 16) & 255] | table[3][m >> 24];
                if (orbit[image] == unvisited) {
                    orbit[image] = id;
                    queue.push_back(image);
                } else if (orbit[image] != id) {
                    throw std::runtime_error("An adjacent swap crossed graph classes");
                }
            }
        }
        visited += queue.size();
    }
    if (visited != universe) throw std::runtime_error("Orbit enumeration did not cover the universe");

    const auto classes = reps.size();
    std::vector<std::vector<Class>> lower(classes), upper(classes);
    std::vector<int> color;
    std::size_t covers = 0;
    for (std::size_t j = 0; j < classes; ++j) {
        const Mask g = reps[j];
        color.push_back(std::popcount(g));
        for (Mask bits = g; bits; bits &= bits - 1) {
            lower[j].push_back(orbit[g ^ (Mask{1} << std::countr_zero(bits))]);
        }
        std::sort(lower[j].begin(), lower[j].end());
        lower[j].erase(std::unique(lower[j].begin(), lower[j].end()), lower[j].end());
        covers += lower[j].size();
        for (auto h : lower[j]) upper[h].push_back(static_cast<Class>(j));
    }

    std::cout << "n=" << n << " labeled=" << visited << " classes=" << classes << " covers=" << covers;
    std::size_t cells = edges.size() + 1;
    for (int iteration = 1; ; ++iteration) {
        std::map<std::vector<int>, int> signatures;
        std::vector<int> next;
        for (std::size_t j = 0; j < classes; ++j) {
            std::vector<int> key{color[j]};
            for (const auto* neighbors : {&lower[j], &upper[j]}) {
                std::vector<int> part;
                for (auto h : *neighbors) part.push_back(color[h]);
                std::sort(part.begin(), part.end());
                key.insert(key.end(), part.begin(), part.end());
                key.push_back(-1);
            }
            auto found = signatures.emplace(key, static_cast<int>(signatures.size()));
            next.push_back(found.first->second);
        }
        const auto refined = signatures.size();
        if (refined < cells) throw std::runtime_error("Refinement merged color classes");
        std::cout << " round" << iteration << "=" << refined;
        if (refined == classes || refined == cells) {
            std::cout << (refined == classes ? " (all classes separated)" : " (stable partition)") << '\n';
            break;
        }
        cells = refined;
        color = std::move(next);
    }
    return {std::move(orbit), std::move(reps)};
}

Mask deleteVertex(Mask graph, int omitted) {
    Mask deletion = 0;
    int originalBit = 0;
    int retainedBit = 0;
    for (int u = 0; u < 8; ++u) {
        for (int v = u + 1; v < 8; ++v, ++originalBit) {
            if (u == omitted || v == omitted) continue;
            deletion |= ((graph >> originalBit) & 1) << retainedBit;
            ++retainedBit;
        }
    }
    return deletion;
}

using Vertices = std::array<int, 8>;

struct GraphModel {
    std::array<Vertices, 8> edge{};

    GraphModel() {
        int bit = 0;
        for (int u = 0; u < 8; ++u) {
            for (int v = u + 1; v < 8; ++v) edge[u][v] = edge[v][u] = bit++;
        }
    }

    bool adjacent(Mask mask, int u, int v) const {
        return u != v && (mask & (Mask{1} << edge[u][v]));
    }

    Vertices degrees(Mask mask) const {
        Vertices result{};
        for (int u = 0; u < 8; ++u) {
            for (int v = 0; v < 8; ++v) result[u] += adjacent(mask, u, v);
        }
        return result;
    }

    Mask extend(Mask base, int neighborhood) const {
        Mask graph = 0;
        int retainedBit = 0;
        for (int u = 0; u < 7; ++u) {
            for (int v = u + 1; v < 7; ++v, ++retainedBit) {
                graph |= ((base >> retainedBit) & 1) << edge[u][v];
            }
            graph |= ((neighborhood >> u) & 1) << edge[u][7];
        }
        return graph;
    }

    bool match(Mask input, Mask canonical, const Vertices& inputDegree,
               const Vertices& canonicalDegree, unsigned used, int u, Vertices& p) const {
        if (u == 8) return true;
        for (int v = 0; v < 8; ++v) {
            if ((used & (1u << v)) != 0 || inputDegree[u] != canonicalDegree[v]) continue;
            bool consistent = true;
            for (int i = 0; i < u; ++i) {
                if (adjacent(input, i, u) != adjacent(canonical, p[i], v)) {
                    consistent = false;
                    break;
                }
            }
            if (!consistent) continue;
            p[u] = v;
            if (match(input, canonical, inputDegree, canonicalDegree, used | (1u << v), u + 1, p))
                return true;
        }
        return false;
    }
};

void writeWitnesses() {
    const auto seven = census(7);
    const auto eight = census(8);
    std::ofstream reps("eight-representatives.tsv");
    std::ofstream extensions("eight-extension-witnesses.tsv");
    if (!reps || !extensions) throw std::runtime_error("Could not open certificate output");
    const GraphModel model;
    for (std::size_t i = 0; i < eight.reps.size(); ++i) {
        Mask g = eight.reps[i];
        reps << i << '\t' << g;
        for (int j = 0; j < 8; ++j) reps << '\t' << seven.orbit[deleteVertex(g, j)];
        reps << '\n';
    }
    std::size_t covered = 0;
    for (std::size_t i = 0; i < seven.reps.size(); ++i) {
        for (int neighborhood = 0; neighborhood < 128; ++neighborhood) {
            const Mask input = model.extend(seven.reps[i], neighborhood);
            const Class target = eight.orbit[input];
            const Mask canonical = eight.reps.at(target);
            Vertices p;
            if (!model.match(input, canonical, model.degrees(input), model.degrees(canonical), 0, 0, p))
                throw std::runtime_error("No permutation witness for extension");
            extensions << i << '\t' << seven.reps[i] << '\t' << neighborhood << '\t'
                << input << '\t' << target << '\t' << canonical;
            for (int v : p) extensions << '\t' << v;
            extensions << '\n';
            ++covered;
        }
    }
    if (!reps || !extensions) throw std::runtime_error("Certificate output failed");
    std::cout << "Extension witnesses: " << covered << '\n';
}

int main(int argc, char** argv) {
    if (argc == 1) {
        for (int n : {4, 5, 6, 7, 8}) census(n);
        return EXIT_SUCCESS;
    }
    if (argc == 2 && std::string_view(argv[1]) == "--witnesses") {
        writeWitnesses();
        return EXIT_SUCCESS;
    }
    std::cerr << "Usage: graph-poset-eight [--witnesses]\n";
    return EXIT_FAILURE;
}
