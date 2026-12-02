# Reproducing the three-square maxima

Use Python 3. Download the two tables into the directory containing `class_maxima.py`, create a `statements` subdirectory there and download the two Lean problem statements into it. Run `python class_maxima.py` from any directory. For a pre-existing contest checkout, pass `--statements path/to/checkout/statements`. The program opens only those four input files.

| File | Author's data or official statement | SHA-256 |
|---|---|---|
| `CLASSNO.out` | [Mark Watkins, fundamental discriminants by ideal class group](https://magma.maths.usyd.edu.au/~watkins/papers/CLASSNO.out) | `7f39d9cf1123124c0d04cfdd2806420667a6fe389c407c9735ee4d2ff8cb6116` |
| `imq_h1000.txt.xz` | [Iwao Kimura, CC0 field list](https://raw.githubusercontent.com/iwaokimura/cln-imq-2k/main/lists/imq_h1000.txt.xz) | `1de0f99b74e50d684c1d717b0b53a3ddb5a7d832c5ccf5c52238b2251980db50` compressed; `075a201c8e7cce6c0b6013423a5d96c6308452afab2fa79882388fc46d8b0c45` decompressed |
| `statements/oeis-a095812.lean` | [Contest statement at upstream commit 21d627e](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/21d627ea253aa87a948ae16348c039ec79688bd9/statements/oeis-a095812.lean) | `b94f91f2032ca03e0c1bef8460cad7a8d69018f047a7ab2d524f1e93ecb80421` |
| `statements/oeis-a096021.lean` | [Contest statement at the same commit](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/21d627ea253aa87a948ae16348c039ec79688bd9/statements/oeis-a096021.lean) | `04dd87143ef3228c5ff5665e18f800bc1787256056290f7ceba0aef49577b2ca` |

The program checks Watkins's raw bytes, Kimura's decompressed bytes against his published checksum, and the two official statements with LF line endings. It also checks the equivalence of the complete tables through class number 100 and counts sorted triples at the proposed maxima. Details of the literature dependencies and the global upper bound are in [the proof](Maxima.md). [Kimura's published checksums](https://raw.githubusercontent.com/iwaokimura/cln-imq-2k/main/lists/SHA256SUMS)
