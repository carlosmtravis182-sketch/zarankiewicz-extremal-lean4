#include <fstream>
#include <iostream>
#include <string>
#include <vector>

// Completely independent 6-nested-loop brute-force verifier for K_{3,3}-free binary matrices.
int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: " << argv[0] << " matrix_file expected_m expected_n [expected_ones]\n";
        return 1;
    }
    std::string path = argv[1];
    int exp_m = std::stoi(argv[2]);
    int exp_n = std::stoi(argv[3]);
    int exp_ones = (argc >= 5) ? std::stoi(argv[4]) : -1;

    std::ifstream in(path);
    if (!in) {
        std::cerr << "ERROR: cannot open " << path << "\n";
        return 2;
    }
    std::vector<std::string> rows;
    std::string line;
    while (std::getline(in, line)) {
        std::string clean;
        for (char ch : line) {
            if (ch == '\r' || ch == ' ' || ch == '\t') continue;
            if (ch != '0' && ch != '1') {
                std::cerr << "ERROR: invalid char '" << ch << "'\n";
                return 3;
            }
            clean.push_back(ch);
        }
        if (!clean.empty()) rows.push_back(clean);
    }

    int m = (int)rows.size();
    if (m != exp_m) {
        std::cerr << "ERROR: row count mismatch: got " << m << ", expected " << exp_m << "\n";
        return 4;
    }
    int ones = 0;
    for (int r = 0; r < m; ++r) {
        if ((int)rows[r].size() != exp_n) {
            std::cerr << "ERROR: col count mismatch at row " << r << "\n";
            return 5;
        }
        for (int c = 0; c < exp_n; ++c) {
            if (rows[r][c] == '1') ones++;
        }
    }
    if (exp_ones >= 0 && ones != exp_ones) {
        std::cerr << "ERROR: ones mismatch: got " << ones << ", expected " << exp_ones << "\n";
        return 6;
    }

    // Exhaustive 6-loop brute-force check over all C(m,3) * C(n,3) 3x3 submatrices
    for (int r1 = 0; r1 < m; ++r1)
      for (int r2 = r1 + 1; r2 < m; ++r2)
        for (int r3 = r2 + 1; r3 < m; ++r3)
          for (int c1 = 0; c1 < exp_n; ++c1) {
            if (rows[r1][c1] != '1' || rows[r2][c1] != '1' || rows[r3][c1] != '1') continue;
            for (int c2 = c1 + 1; c2 < exp_n; ++c2) {
              if (rows[r1][c2] != '1' || rows[r2][c2] != '1' || rows[r3][c2] != '1') continue;
              for (int c3 = c2 + 1; c3 < exp_n; ++c3) {
                if (rows[r1][c3] == '1' && rows[r2][c3] == '1' && rows[r3][c3] == '1') {
                  std::cerr << "FAIL: K_{3,3} found at rows (" << r1 << "," << r2 << "," << r3
                            << ") cols (" << c1 << "," << c2 << "," << c3 << ")\n";
                  return 7;
                }
              }
            }
          }

    // Also run unconditional total count of submatrices without early skip just for absolute certainty
    long long total_k33 = 0;
    for (int r1 = 0; r1 < m; ++r1)
      for (int r2 = r1 + 1; r2 < m; ++r2)
        for (int r3 = r2 + 1; r3 < m; ++r3) {
          int common = 0;
          for (int c = 0; c < exp_n; ++c) {
            if (rows[r1][c] == '1' && rows[r2][c] == '1' && rows[r3][c] == '1') common++;
          }
          if (common >= 3) total_k33 += (long long)common * (common - 1) * (common - 2) / 6;
        }
    if (total_k33 != 0) {
        std::cerr << "FAIL: K_{3,3} count = " << total_k33 << "\n";
        return 8;
    }

    std::cout << "CPP_BRUTEFORCE_OK: " << m << "x" << exp_n << " ones=" << ones << " K33=0\n";
    return 0;
}
