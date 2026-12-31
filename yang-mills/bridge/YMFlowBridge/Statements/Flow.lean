/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7) and the helper file Family in
`Formal`; nothing is copied from them.
-/
import YMFlowBridge.Defs.Average
import YMFlowBridge.Defs.Energy
import Family

/-!
# T8, T9, T9F. The one-step density lemma, the stopped recursion, the law of the flow

Native levels are numbered from the coarsest torus (A-correspondence.tex:287): the paper's field `U_m` of a run of
depth `nn` lives at OpenAI's level `nn - m`. A run is a family `us i` of OpenAI representatives, one at every native
level `i ≤ nn`; its coefficients are `βs m = (us (nn - m)).beta`.

* `T8` — "for StepData with Branches and penalty one, a strictly positive integrable f and γ ∈ ℝ,
  push γ f is strictly positive, finite and continuous, and ∫ push γ f = ∫ f." (Penalty one is not needed.)
* `T9` — Wilson's density at the top, and as long as all coefficients so far are in their
  bands, `Issues.advances` on the singleton interval gives the next representative with `Lives` and `Relays`.
  A fuller form of T9 also names the stopping index `m*` and says that the densities are positive and continuous. `T9.Stmt`
  says neither: the stopping is the Core's `Defined`, and the positivity, the continuity and the law of each
  density are conclusions of `T9F`.
* `T9F` — new: the Core's law `flowLaw` of the Bridge's `Q`, at every `m+1` for which `U_{m+1}` is defined, has the
  energy `-log u.eval + log ∫ u.eval` of the representative `u = us (nn - (m+1))`, which is positive and continuous.
  This identification of the Core's law with OpenAI's
  densities is new mathematics (T6(c), T8, T0(b), T0(d), T0(e), Fubini) and is therefore a statement of its own.
  T0(b) enters because the Core's bands are written with `hseq` and OpenAI's with `hatBeta` (`hseq_eq_hat`).
-/

noncomputable section

namespace Bridge

open YMFlow MeasureTheory YM YM.RG YM.RG.Supply YM.Wilson

/-- **T8. One-step density lemma**. -/
def T8.Stmt : Prop :=
  ∀ {Gg : Gauge} {c f : Lattice.Side} (S : StepData c f), S.patch.Branches S.kernel Gg →
    ∀ (γ : ℝ) (Fn : Config Gg f → ℝ), (∀ U, 0 < Fn U) → Integrable Fn (prior Gg f) →
      (∀ V, 0 < S.push γ Fn V) ∧ Continuous (S.push γ Fn) ∧
        ∫ V, S.push γ Fn V ∂(prior Gg c) = ∫ U, Fn U ∂(prior Gg f)

/-- **T9a. Start** ("Issues.initial"): for every `β` in the band of the top level there is a
representative at the top with coefficient `β`, Wilson's density, and `Lives`. -/
def T9a.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)) (b : Lattice.Side) (F : HS.PrefixFamily p b) (nn v : ℕ) (β : ℝ),
    β ∈ Shoot.band (F.levels nn) nn →
    ∃ u : Rep (G n) ((F.levels nn).S.side nn v),
      u.beta = β ∧ u.eval = bare β ∧ Shoot.Lives (F.R nn) nn nn v u

/-- **T9b. One advance** ("then Issues.advances on [0, 0] with the constant curve"): a
representative at level `i + 1 ≤ nn` with `Lives` and coefficient in its band has a successor at level `i` with
`Lives`, related to it by `Relays`. (Proof: the constant curve on `[0, 0]` passes every `Curve` test, the deviation
budget witnessed by the zero sequence.) -/
def T9b.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)) (b : Lattice.Side) (F : HS.PrefixFamily p b) (nn v i : ℕ), i < nn →
    ∀ w : Rep (G n) ((F.levels nn).S.side (i + 1) v), Shoot.Lives (F.R nn) nn (i + 1) v w →
      w.beta ∈ Shoot.band (F.levels nn) (i + 1) →
      ∃ u : Rep (G n) ((F.levels nn).S.side i v),
        Shoot.Lives (F.R nn) nn i v u ∧ (F.R nn).Relays nn i v u w

/-- **T9. Stopped recursion**, in OpenAI's carriers: for a prefix family, every depth
`nn ≥ 1`, every period index `v` and every `β` in the band of the top level, there is a run `us` which starts with
Wilson's density at `β`, and which at every native level `i < nn` whose finer coefficients are all in their bands
has a representative with `Lives` related by `Relays` to the one above. The output coefficient is not required to
lie in its band. The statement has no stopping index and says nothing about the positivity or continuity of the
densities; these are in T9F. (Proof: T9a at the top, then T9b downwards by recursion on the level, as long as the
bands hold; below the first exit any representative.) -/
def T9.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)) (b : Lattice.Side) (F : HS.PrefixFamily p b) (nn : ℕ), 1 ≤ nn → ∀ (v : ℕ) (β : ℝ),
    β ∈ Shoot.band (F.levels nn) nn →
    ∃ us : (i : ℕ) → Rep (G n) ((F.levels nn).S.side i v),
      (us nn).beta = β ∧ (us nn).eval = bare β ∧
      ∀ i, i < nn → (∀ j, i < j → j ≤ nn → (us j).beta ∈ Shoot.band (F.levels nn) j) →
        Shoot.Lives (F.R nn) nn i v (us i) ∧ (F.R nn).Relays nn i v (us i) (us (i + 1))

/-- **T9F. The law of the flow** (new; uses T0(b), T0(d), T0(e), T6(c), T8; its hypotheses are the conclusions of T3
and T9, and the measurability of T6(a)): for the Bridge's `Q` with the kernel of a
sheet of penalty one, the Core's law of `U_{m+1}` (`flowLaw`, defined only when `U_{m+1}` is defined) has the energy
of the representative at native level `nn - (m+1)` of a run of T9, on the torus of the same side, and that
representative's density is positive and continuous. The hypotheses are the conclusions of T9 and the period of
T3. -/
def T9F.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.first = 4 → p.kernel.penalty = 1 →
  ∀ (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) (F : HS.PrefixFamily p b)
    (hQ : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc),
      Measurable fun x : Field (Torus Lf) (SU (n + 2)) × Ω Lc => Q (n := n) p.kernel b hb3 ho h x.1 x.2)
    (nn v : ℕ) (L' : ℕ+), (((F.levels nn).S.period v : ℕ+) : ℕ) = L' →
    ∀ us : (i : ℕ) → Rep (G n) ((F.levels nn).S.side i v),
      (us nn).eval = bare (us nn).beta →
      (∀ i, i < nn → (∀ j, i < j → j ≤ nn → (us j).beta ∈ Shoot.band (F.levels nn) j) →
        (F.R nn).Relays nn i v (us i) (us (i + 1))) →
      ∀ βs : ℕ → ℝ, (∀ m, βs m = (us (nn - m)).beta) →
      ∀ (m : ℕ) (hm : Defined (n + 2) b F.bar nn βs (m + 1)),
        ∃ hside : sideAt b b.pos nn L' (m + 1) = (F.levels nn).S.side (nn - (m + 1)) v,
          (∀ U, 0 < (us (nn - (m + 1))).eval U) ∧ Continuous (us (nn - (m + 1))).eval ∧
          IsEnergy (flowLaw b b.pos F.bar (Q (n := n) p.kernel b hb3 ho) hQ nn L' βs (m + 1) hm)
            (repEnergyAt (us (nn - (m + 1))) hside (Real.log (repMass (us (nn - (m + 1))))))

end Bridge
