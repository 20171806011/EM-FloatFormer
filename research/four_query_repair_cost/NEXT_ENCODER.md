# Next experiment: replace the residue representation

## Stop repeating the solved repair problem

The minimum additional coefficient for ALL measurable labels appended to
the old cache is now 1/8. Moreover, any complete message that still
determines the old anchor and its two fine residues has total cost
log2(1/epsilon)+O(1), even if W is discarded or redesigned. A new coloring
of the same messages, a different per-label action, or a more expressive
shared reader cannot beat those conclusions.

The all-code four-query problem remains open: arbitrary encoders need not
retain that core. The new lower bounds do not supply a reduction from an
arbitrary encoder to a core-retaining one, and no such reduction should be
assumed. The unrestricted liminf/limsup interval remains [7/8,1].

## One concrete falsifiable next task

Keep the original compact source, exact-state encoder, four late questions,
one Gaussian reading, unrestricted message-dependent action and average
squared risk. Start with the same coarse anchor/W code, but replace BOTH
fine residue coordinates together:

    X_r = G_r (z, z-F(s))^T,
    encode floor(X_{r,i}/Delta_{r,i}) mod K_{r,i}, i=1,2.

G_r is any specified invertible 2-by-2 real matrix independent of the
sample; it may depend on r. Periods K_{r,i}Delta_{r,i} may differ. All
integer alphabets, changing coordinate ranges, conditioning of G_r and
additional coarse fields must be counted. A sample-dependent choice of
matrix or weights is another finite message and cannot be free. A global
matrix is an operator and does not itself contain sample information.

This is a deliberately concrete next family, not a claimed normal form
for all encoders. Rotating or shearing the quantization coordinates may
prevent the old anchor/residue tuple from being recoverable, so the new
core-retention theorem cannot simply be applied. Conversely an invertible
change of unquantized coordinates does not automatically improve a finite
cache: the quantized message and its ranges have to be analyzed.

For each candidate, first derive the bounded feasible alias sets in every
complete message and each question's single chosen action. Then prove
risk bounds under the CONTINUOUS source, not a sampled-color graph. Test
whether a precision-dependent basis and periods let four questions share
the same stored bits with coefficient strictly below 1.

Stop and archive either:

* a rigorous construction with some fixed eta>0 and
  b<=(1-eta)log2(1/epsilon)+o(log(1/epsilon)), refuting the bold conjecture; or
* a uniform coefficient-1 obstruction for the precisely stated family,
  allowing all its declared precision-dependent parameters.

If a proof needs bounded condition numbers, fixed matrices, regular cells
or special readouts, state that restriction and do not report an all-code
result. A counterexample to a proposed alias-count lemma is also a valid
checkpoint if it identifies a positive-mass failure, not a zero-mass pair.
After one such checkpoint, reconsider the encoder family instead of
mechanically repeating finite simulations or a failed basis.

## The bold conjecture, still unproved

Four-question rigidity: {0,1/2,1,sqrt(2)-1} forces coefficient 1 for every
encoder in the original one-read model. Intuitively, three questions can
share a wrapped coordinate system; the fourth may force globally
incompatible answers to remain distinguishable before the question arrives.

The new work proves a large repair/retention obstruction, but a completely
reorganized cache can still disprove this conjecture. The next task is
designed to try to do exactly that. Shared computation may become useful
with such a different representation; no result here forbids that.
