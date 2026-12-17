"""Rebuild the optional D=8..13 comparison figure, using matplotlib."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from clock.check import fixed
from paths.check import moves, replay


def main():
    powers = [[float(m) for m in replay(9, path)[1]] for path in moves(9)]

    def gap(d):
        ea, eb = [fixed([1.] * len(p), p, d)[2] for p in powers]
        return eb - ea

    d_star = (10.05076726 + 10.05076727) / 2
    ds = [8 + k / 80 for k in range(401)] + [d_star]
    ds.sort()
    ys = [gap(d) for d in ds]
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "svg.fonttype": "none", "svg.hashsalt": "reversible-clock-v1"})
    fig, ax = plt.subplots(figsize=(7.2, 3.6), layout="constrained")
    ax.axhline(0, color="#667085", lw=0.8)
    ax.axvline(d_star, color="#667085", lw=0.9, ls=":")
    ax.plot(ds, ys, color="#17597c", lw=2.5)
    ax.fill_between(ds, ys, 0, where=[y < 0 for y in ys], color="#c7e6dd")
    ax.fill_between(ds, ys, 0, where=[y >= 0 for y in ys], color="#d9e6f1")
    ax.scatter([d_star, 12], [0, gap(12)], color="#17597c", s=24, zorder=3)
    ax.annotate("Switch at D ≈ 10.05077", (d_star, 0), xytext=(10.32, 1.4),
                arrowprops={"arrowstyle": "-", "color": "#667085"})
    ax.annotate("D = 12, gap ≈ −0.43837", (12, gap(12)), xytext=(10.88, -1.2),
                arrowprops={"arrowstyle": "-", "color": "#667085"})
    ax.set(xlim=(8, 13), ylim=(-1.6, max(ys) + 0.2), xlabel="Deadline D (normalized time)",
           ylabel="Energy of 19 steps minus 17 steps", title="Nine-node clean reversible line   ·   M = 9")
    ax.spines[["top", "right"]].set_visible(False)
    fig.savefig(Path(__file__).with_name("deadline.svg"), metadata={"Date": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
