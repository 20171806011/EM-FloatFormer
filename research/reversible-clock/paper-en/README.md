# When Does More Memory Save Energy?

**A Retention–Recomputation Theorem for Reversible Schedules**  
English working draft, 10 December 2026.

- [Read the PDF](retention-recomputation.pdf)
- [Editable LaTeX source](retention-recomputation.tex)
- [Exact CPU and Lean artifacts](https://github.com/20171806011/EM-FloatFormer/tree/0b12a86b7867ed6351863ecad3fa86b0c4929a23/research/reversible-clock/frontier-v4)
- [Line-model background and literature review](https://github.com/20171806011/EM-FloatFormer/tree/9219b5ded631422ce9c07ac594e93e7b1fc8da53/research/reversible-clock/frontier-v3)

The manuscript proves a weighted retain-versus-recompute theorem for serial reversible schedules. It gives a sufficient deadline regime for strictly positive marginal memory gains and an exactly certified counterexample to diminishing returns. It is a working draft rather than an accepted publication or a hardware energy report.

Build with a normally initialized TeX Live installation (pdfLaTeX; no network or shell escape is needed):

```sh
bash build.sh /tmp/retention-paper
sha256sum -c SHA256SUMS
```

The checksum command validates the files committed here; a different TeX or font release can produce a differently encoded PDF.
