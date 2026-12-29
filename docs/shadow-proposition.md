# The protected direction

Kari A Light’s proposition to Levent Alpöge

> The object behind the shadows carries a protected direction - one that stays exactly fixed while everything else moves.
> In my system it exists and is proved (KAL9 mean_conserved, KAL10 conserved_coord, KAL7 mixed_hessian_block_vanishes, KAL6 no_pinning).
> I propose we find it in your construction; if it is there, your definition and my object are the same thing.

## What Lean checks

[`protected_direction`](../ExistenceSystem/ShadowProposition.lean) brings together four results under their original hypotheses.

- **KAL6** — For each closed family of indices, a uniform shift leaves the term unchanged. Every positive-order derivative in the shift vanishes.
- **KAL7** — If the potential is invariant under free shifts, the mixed derivative with a free direction vanishes everywhere.
- **KAL10** — Along a gradient flow of this continuously differentiable potential, the coordinate along a free direction stays fixed when the constant symmetric mobility sends that direction to a multiple of itself.
- **KAL9** — The field mean stays fixed when its rate is proportional to the net flux and that flux is zero.

The proof takes the direction and the flow as inputs. It allows other coordinates to move. The field mean and the abstract flow coordinate have separate proofs.

## What the bridge asks

To build an `Interface`, split the space into determined and free parts. Identify the conserved free mean with a coordinate along a nonzero free direction. Prove invariance and zero mixed coupling for the same potential.

At each height, let `r` measure displacement from the line `Re z = 1/2` in the **determined** direction. The response is the derivative of the potential in that direction. Show that it vanishes at the line with positive slope. Specify the zeros of interest by a predicate `Z` and show that each makes the response vanish at its own height and displacement.

`ProposedBridge` asks whether every such zero lies on the line. **The interface alone is insufficient in general.** Take the plane with free coordinate y, a constant path and potential x²/2 − 4x³/3. Starting at (0, t) at height t, the response r(1 − 4r) has slope one at zero and vanishes again at r = 1/4. The zero of z ↦ z − 3/4 therefore passes the response test off the line.

Lean proves one sufficient extra condition in `pinned_of_monotone`. If the response is nondecreasing between the line and each candidate zero, two distinct zeros would force a flat segment, contradicting the slope. The joint task is to find the direction in Levent’s construction, justify global control and test the proposed identification.

## Check the proof

From the repository root with [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build
checks/item-logs.sh ShadowProposition
```

Open [ShadowProposition.lean](../ExistenceSystem/ShadowProposition.lean) alongside [KAL6](../ExistenceSystem/KAL6.lean), [KAL7](../ExistenceSystem/KAL7.lean), [KAL9](../ExistenceSystem/KAL9.lean) and [KAL10](../ExistenceSystem/KAL10.lean). The [axiom log](../logs/ShadowProposition-print-axioms.log) covers both proved statements. The bridge is a definition, with no proof assumed.
