module

public import YMFlow.M3.Proofs.Annulus.Smooth
public import YMFlow.M3.Proofs.Annulus.Zero
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import YMFlow.Lib.Poly.Poly03

/-!
# l.annulus, helper: `𝔄_R` is integrable (step 2)

`[t²]` of a function smooth in `(t, x)` is continuous in `x` (`tc2_cont`, derivatives with a parameter); the factors
of `𝔙_x` and `𝔑_x` are smooth in `(t, x)` at `x ≠ 0` (`Smooth`), so `𝔄_R` is continuous on `x ≠ 0`; it vanishes off
the compact annulus `R ≤ |x| ≤ 2R` (`Zero`), hence it is integrable.
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open MeasureTheory Filter Topology

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ}

private lemma ca_sum {ι X : Type} [TopologicalSpace X] {s : Finset ι} {f : ι → X → ℝ} {x : X}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun a => ∑ i ∈ s, f i a) x :=
  tendsto_finsetSum s h

/-- `[t²]` of a function smooth in `(t, x)` is continuous in `x`. -/
lemma tc2_cont {Φ : ℝ × (Dir → ℝ) → ℝ} (hΦ : ∀ t x, x ≠ 0 → ContDiffAt ℝ ∞ Φ (t, x))
    {x₀ : Dir → ℝ} (hx₀ : x₀ ≠ 0) : ContinuousAt (fun x => taylorCoeff 2 (fun t => Φ (t, x))) x₀ := by
  set Φ1 : ℝ × (Dir → ℝ) → ℝ := fun q => deriv (fun s => Φ (s, q.2)) q.1
  have h1 : ∀ t x, x ≠ 0 → ContDiffAt ℝ ∞ Φ1 (t, x) := by
    intro t x hx
    have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (q : ℝ × (Dir → ℝ)) (s : ℝ) => Φ (s, q.2)) ((t, x), t) :=
      ContDiffAt.comp (g := Φ) (f := fun z : (ℝ × (Dir → ℝ)) × ℝ => (z.2, z.1.2)) ((t, x), t) (hΦ t x hx)
        (by fun_prop)
    exact (hf.fderiv (g := fun q : ℝ × (Dir → ℝ) => q.1) contDiffAt_fst (m := ∞) le_rfl).clm_apply contDiffAt_const
  set Φ2 : ℝ × (Dir → ℝ) → ℝ := fun q => deriv (fun s => Φ1 (s, q.2)) q.1
  have h2 : ContDiffAt ℝ ∞ Φ2 (0, x₀) := by
    have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (q : ℝ × (Dir → ℝ)) (s : ℝ) => Φ1 (s, q.2))
        ((0, x₀), 0) :=
      ContDiffAt.comp (g := Φ1) (f := fun z : (ℝ × (Dir → ℝ)) × ℝ => (z.2, z.1.2)) ((0, x₀), 0) (h1 0 x₀ hx₀)
        (by fun_prop)
    exact (hf.fderiv (g := fun q : ℝ × (Dir → ℝ) => q.1) contDiffAt_fst (m := ∞) le_rfl).clm_apply contDiffAt_const
  have e : ∀ x, taylorCoeff 2 (fun t => Φ (t, x)) = Φ2 (0, x) / 2 := by
    intro x
    simp only [taylorCoeff, Φ2, Φ1, Nat.factorial_two, Nat.cast_ofNat]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [e]
  exact (h2.continuousAt.comp (f := fun x => ((0 : ℝ), x)) (by fun_prop)).div_const 2

/-! ## The graphs -/

lemma cd_cPair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L0 L1 L2 : E → LieEnd N} {p : E}
    (h0 : SmE L0 p) (h1 : SmE L1 p) (h2 : SmE L2 p) :
    ContDiffAt ℝ ∞ (fun q => cPair (L0 q) (L1 q) (L2 q)) p := by
  unfold cPair
  refine ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => ContDiffAt.sum fun γ _ =>
    ContDiffAt.sum fun α' _ => ContDiffAt.sum fun β' _ => ContDiffAt.sum fun γ' _ => ?_
  exact (((contDiffAt_const.mul (h0 α' α)).mul (h1 β' β)).mul (h2 γ' γ)).mul contDiffAt_const

lemma sm_vgraphFactor (X : Lie N) {Λ : Dir → Dir → P3 → LieEnd N}
    (hΛ : ∀ k l (q : P3), q.2.2 ≠ 0 → SmE (Λ k l) q) (b : Fin 3) (σ : Equiv.Perm (Fin 3)) (i j i' j' : Dir)
    {p : P3} (hp : p.2.2 ≠ 0) :
    SmE (fun q : P3 => vgraphFactor X (fun t k l y => Λ k l (t, q.2.1, y)) b σ i j i' j' q.1 q.2.2) p := by
  unfold vgraphFactor
  simp only []
  generalize (![j, i, j] : Fin 3 → Dir) b = k0
  generalize (![j', i', j'] : Fin 3 → Dir) (σ b) = l0
  have hD2 : ∀ q : P3, q.2.2 ≠ 0 →
      SmE (fun q : P3 => Dop2 X q.1 (fun y => Λ k0 l0 (q.1, q.2.1, y)) i' q.2.2) q :=
    fun q hq => sm_Dop2 X (hΛ k0 l0) i' hq
  by_cases hs : σ b = 0 <;> simp only [hs, ↓reduceIte] <;> by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte]
  · exact sm_Dop1 X hD2 i hp
  · exact hD2 p hp
  · exact sm_Dop1 X (hΛ k0 l0) i hp
  · exact hΛ k0 l0 p hp

private lemma cd_diag : ContDiff ℝ ∞ (fun q : ℝ × (Dir → ℝ) => ((q.1, q.2, q.2) : P3)) := by fun_prop

/-- `x ↦ 𝔙_x(G)` is continuous at `x ≠ 0` for lines `G_b(t)_{kl}(y) = Λ_{bkl}(t, x, y)` smooth at `y ≠ 0`. -/
lemma cont_Vgraph (X : Lie N) {Λ : Fin 3 → Dir → Dir → P3 → LieEnd N}
    (hΛ : ∀ b k l (q : P3), q.2.2 ≠ 0 → SmE (Λ b k l) q) {x₀ : Dir → ℝ} (hx₀ : x₀ ≠ 0) :
    ContinuousAt (fun x => Vgraph X x (fun b t k l y => Λ b k l (t, x, y))) x₀ := by
  unfold Vgraph
  refine ContinuousAt.mul continuousAt_const (ca_sum fun σ _ => ContinuousAt.mul continuousAt_const
    (ca_sum fun i _ => ca_sum fun j _ => ca_sum fun i' _ => ca_sum fun j' _ => ?_))
  have key : ∀ b : Fin 3, ∀ (t : ℝ) (x : Dir → ℝ), x ≠ 0 →
      SmE (fun q : ℝ × (Dir → ℝ) => vgraphFactor X (fun t k l y => Λ b k l (t, q.2, y)) b σ i j i' j' q.1 q.2)
        (t, x) := by
    intro b t x hx
    have hx' : ((t, x, x) : P3).2.2 ≠ 0 := hx
    have h1 := sm_vgraphFactor X (hΛ b) b σ i j i' j' (p := (t, x, x)) hx'
    have h2 := h1.comp (p' := (t, x)) cd_diag.contDiffAt rfl
    exact h2
  have hc := tc2_cont (Φ := fun q => cPair (vgraphFactor X (fun t k l y => Λ 0 k l (t, q.2, y)) 0 σ i j i' j' q.1 q.2)
    (vgraphFactor X (fun t k l y => Λ 1 k l (t, q.2, y)) 1 σ i j i' j' q.1 q.2)
    (vgraphFactor X (fun t k l y => Λ 2 k l (t, q.2, y)) 2 σ i j i' j' q.1 q.2))
    (fun t x hx => cd_cPair (key 0 t x hx) (key 1 t x hx) (key 2 t x hx)) hx₀
  dsimp only at hc ⊢
  exact hc

/-- `x ↦ 𝔑_x(N', G, N)` is continuous at `x ≠ 0` for lines smooth at `y ≠ 0`. -/
lemma cont_Ngraph {A C : Dir → P3 → LieEnd N} {B : Dir → Dir → P3 → LieEnd N}
    (hA : ∀ k (q : P3), q.2.2 ≠ 0 → SmE (A k) q) (hB : ∀ k l (q : P3), q.2.2 ≠ 0 → SmE (B k l) q)
    (hC : ∀ k (q : P3), q.2.2 ≠ 0 → SmE (C k) q) {x₀ : Dir → ℝ} (hx₀ : x₀ ≠ 0) :
    ContinuousAt (fun x => Ngraph x (fun t k y => A k (t, x, y)) (fun t k l y => B k l (t, x, y))
      (fun t k y => C k (t, x, y))) x₀ := by
  unfold Ngraph
  refine ContinuousAt.mul continuousAt_const (ca_sum fun i _ => ca_sum fun i' _ => ?_)
  have kA : ∀ (k : Dir) (t : ℝ) (x : Dir → ℝ), x ≠ 0 → SmE (fun q : ℝ × (Dir → ℝ) => A k (q.1, q.2, q.2)) (t, x) :=
    fun k t x hx => by have h := (hA k (t, x, x) hx).comp (p' := (t, x)) cd_diag.contDiffAt rfl; exact h
  have kB : ∀ (k l : Dir) (t : ℝ) (x : Dir → ℝ), x ≠ 0 →
      SmE (fun q : ℝ × (Dir → ℝ) => B k l (q.1, q.2, q.2)) (t, x) :=
    fun k l t x hx => by have h := (hB k l (t, x, x) hx).comp (p' := (t, x)) cd_diag.contDiffAt rfl; exact h
  have kC : ∀ (k : Dir) (t : ℝ) (x : Dir → ℝ), x ≠ 0 → SmE (fun q : ℝ × (Dir → ℝ) => C k (q.1, q.2, q.2)) (t, x) :=
    fun k t x hx => by have h := (hC k (t, x, x) hx).comp (p' := (t, x)) cd_diag.contDiffAt rfl; exact h
  exact tc2_cont (Φ := fun q => cPair (A i (q.1, q.2, q.2)) (B i i' (q.1, q.2, q.2)) (C i' (q.1, q.2, q.2)))
    (fun t x hx => cd_cPair (kA i t x hx) (kB i i' t x hx) (kC i' t x hx)) hx₀

/-! ## `𝔄_R` -/

section Aint

variable {χ : ℝ → ℝ} {R : ℝ}

lemma sm_NcircStar (X : Lie N) (hR : R ≠ 0) (k : Dir) {p : P3} (hp : p.2.2 ≠ 0) :
    SmE (fun q : P3 => NcircStar X q.1 R k q.2.2) p := by
  have h := sm_Dop1 X (L := fun q : P3 => Scirc X q.1 R q.2.2) (fun q hq => sm_Scirc X hR hq) k hp
  exact h

lemma sm_Ncirc (X : Lie N) (hR : R ≠ 0) (k : Dir) {p : P3} (hp : p.2.2 ≠ 0) :
    SmE (fun q : P3 => Ncirc X q.1 R k q.2.2) p := by
  have h := sm_Dop2 X (L := fun q : P3 => Scirc X q.1 R q.2.2) (fun q hq => sm_Scirc X hR hq) k hp
  exact h

lemma sm_NchiStar (hχ : ContDiff ℝ ∞ χ) (X : Lie N) (k : Dir) {p : P3} (hp : p.2.2 ≠ 0) :
    SmE (fun q : P3 => NchiStar χ X q.1 R k q.2.2) p := by
  have hn : ((p.1, p.2.1, -p.2.2) : P3).2.2 ≠ 0 := neg_ne_zero.2 hp
  have hg : ContDiffAt ℝ ∞ (fun q : P3 => ((q.1, q.2.1, -q.2.2) : P3)) p := by fun_prop
  have h := ((sm_NchiCirc hχ X R k hn).comp hg rfl).transpose
  exact h

/-- **`𝔄_R` is continuous at `x ≠ 0`.** -/
lemma cont_Aint (hχ : IsCutoff χ) (hR : R ≠ 0) (X : Lie N) {x₀ : Dir → ℝ} (hx₀ : x₀ ≠ 0) :
    ContinuousAt (Aint χ X R) x₀ := by
  have cd := hχ.1
  let ΛG : Dir → Dir → P3 → LieEnd N := fun k l q => Gcirc X q.1 R k l q.2.2
  let ΛGx : Dir → Dir → P3 → LieEnd N := fun k l q => GchiLine χ X q.1 R q.2.1 k l q.2.2
  have hG : ∀ k l (q : P3), q.2.2 ≠ 0 → SmE (ΛG k l) q := fun k l q hq => sm_Gcirc X hR k l hq
  have hGx : ∀ k l (q : P3), q.2.2 ≠ 0 → SmE (ΛGx k l) q := fun k l q hq => sm_GchiLine cd X R k l hq
  have hV : ∀ b₀ : Fin 3, ContinuousAt (fun x => Vgraph X x
      (fun b t k l y => (if b = b₀ then ΛGx else ΛG) k l (t, x, y))) x₀ := by
    intro b₀
    refine cont_Vgraph X (Λ := fun b => if b = b₀ then ΛGx else ΛG) (fun b k l q hq => ?_) hx₀
    by_cases hb : b = b₀
    · simp only [hb, ↓reduceIte]; exact hGx k l q hq
    · simp only [hb, ↓reduceIte]; exact hG k l q hq
  have e : ∀ x : Dir → ℝ, ∀ b₀ : Fin 3, (fun b t k l y => (if b = b₀ then ΛGx else ΛG) k l (t, x, y)) =
      (fun b : Fin 3 => if b = b₀ then (fun t => GchiLine χ X t R x : MatLine N) else fun t => Gcirc X t R) := by
    intro x b₀; funext b; by_cases hb : b = b₀ <;> simp [hb, ΛG, ΛGx]
  have v0 : ∀ x : Dir → ℝ, (![fun t => GchiLine χ X t R x, fun t => Gcirc X t R, fun t => Gcirc X t R] : Fin 3 → MatLine N)
      = fun b => if b = 0 then (fun t => GchiLine χ X t R x : MatLine N) else fun t => Gcirc X t R := by
    intro x; funext b; fin_cases b <;> rfl
  have v1 : ∀ x : Dir → ℝ, (![fun t => Gcirc X t R, fun t => GchiLine χ X t R x, fun t => Gcirc X t R] : Fin 3 → MatLine N)
      = fun b => if b = 1 then (fun t => GchiLine χ X t R x : MatLine N) else fun t => Gcirc X t R := by
    intro x; funext b; fin_cases b <;> rfl
  have v2 : ∀ x : Dir → ℝ, (![fun t => Gcirc X t R, fun t => Gcirc X t R, fun t => GchiLine χ X t R x] : Fin 3 → MatLine N)
      = fun b => if b = 2 then (fun t => GchiLine χ X t R x : MatLine N) else fun t => Gcirc X t R := by
    intro x; funext b; fin_cases b <;> rfl
  have c0 := hV 0
  have c1 := hV 1
  have c2 := hV 2
  have c3 := cont_Vgraph X (Λ := fun _ => ΛG) (fun _ k l q hq => hG k l q hq) hx₀
  simp only [e] at c0 c1 c2
  have n1 := cont_Ngraph (A := fun k q => NchiStar χ X q.1 R k q.2.2) (B := ΛG)
    (C := fun k q => Ncirc X q.1 R k q.2.2) (fun k q hq => sm_NchiStar cd X k hq) hG
    (fun k q hq => sm_Ncirc X hR k hq) hx₀
  have n2 := cont_Ngraph (A := fun k q => NcircStar X q.1 R k q.2.2)
    (B := fun k l q => GchiCirc χ X q.1 R k l q.2.2) (C := fun k q => Ncirc X q.1 R k q.2.2)
    (fun k q hq => sm_NcircStar X hR k hq) (fun k l q hq => sm_GchiCirc cd X R k l hq)
    (fun k q hq => sm_Ncirc X hR k hq) hx₀
  have n3 := cont_Ngraph (A := fun k q => NcircStar X q.1 R k q.2.2) (B := ΛG)
    (C := fun k q => NchiCirc χ X q.1 R k q.2.2) (fun k q hq => sm_NcircStar X hR k hq) hG
    (fun k q hq => sm_NchiCirc cd X R k hq) hx₀
  have n4 := cont_Ngraph (A := fun k q => NcircStar X q.1 R k q.2.2) (B := ΛG)
    (C := fun k q => Ncirc X q.1 R k q.2.2) (fun k q hq => sm_NcircStar X hR k hq) hG
    (fun k q hq => sm_Ncirc X hR k hq) hx₀
  have hc : ContinuousAt (chiBr χ R 1) x₀ := (cd_chiBr cd R 1).continuous.continuousAt
  have hsum := ((((((c0.add c1).add c2).add n1).add n2).add n3).sub
    ((((continuousAt_const : ContinuousAt (fun _ : Dir → ℝ => (2 : ℝ)) x₀).mul hc)).mul (c3.add n4)))
  refine hsum.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx
  rw [Aint, if_neg hx]
  simp only [v0, v1, v2]
  rfl

/-- **`𝔄_R` is integrable** (B:955: it is smooth and vanishes outside the annulus). -/
theorem integrable_Aint (hχ : IsCutoff χ) (hR : 0 < R) (X : Lie N) : Integrable (Aint χ X R) := by
  set K := {x : Dir → ℝ | R ≤ enorm4 x ∧ enorm4 x ≤ 2 * R}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const YMFlow.Lib.Misc.continuous_enorm4).inter (isClosed_le YMFlow.Lib.Misc.continuous_enorm4 continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : Dir → ℝ)) (r := 2 * R)).subset fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (YMFlow.Lib.Poly.norm_le_enorm4 x).trans hx.2
  have hcont : ContinuousOn (Aint χ X R) K := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := hx.1
      simp [enorm4, esq] at this
      linarith
    exact (cont_Aint hχ hR.ne' X hx0).continuousWithinAt
  exact (hcont.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero fun x hx => Aint_off hχ hR X hx

end Aint

end YMFlow.M3.Proofs.Annulus
