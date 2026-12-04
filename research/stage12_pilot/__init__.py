"""EM-FloatFormer Stage 12 Pilot package.

Kept intentionally import-light so process-isolated modules (e.g., ``neural_worker.py``)
inside ``research.stage12_pilot`` never pull oracle, parser, or data-loader modules
into ``sys.modules`` on package import.
"""

__version__ = "12.0.0"
__all__: list[str] = []
