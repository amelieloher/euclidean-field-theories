module

public import YMFlow.M2.Proofs.FixedField.P1.TGauge
public import YMFlow.M2.Proofs.FixedField.P1.Spec
public import YMFlow.M2.Proofs.FixedField.S1.Dir
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.Laplace.RQ17
public import YMFlow.Lib.Misc.RR1
import YMFlow.Lib.Critical.XN1
import YMFlow.Lib.SUChart.SUChart04

/-!
# l.fixedfield (i), helper: the second derivative under a gauge transformation on a torus

`Φ(exp(A)ḡU, γV) = Φ(exp(Ad_{ḡ⁻¹}A)U, V)` near `A = 0` (`expMul_gaugeAct`, `torusPhi_gauge`), so
`critHessT(γV, ḡU) = R critHessT(V, U) Rᵀ` with the block orthogonal matrix `R = adMat ḡ` of the adjoint action on
the colours of each link (`critHessT_gauge`), when `A ↦ Φ(exp(A)U, V)` is `C²` at `0`. Then the same holds for
`log 𝒞` (`logCfieldT_gauge`, by `matHoloC_orth`), and the colour trace on one link is invariant
(`link_trace_conj`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Matrix

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem inner_basis_adSU (V : SU N) (α β : LieIdx N) :
    inner ℝ (lieBasis N β) (adSU V (lieBasis N α)) = inner ℝ (adSU V⁻¹ (lieBasis N β)) (lieBasis N α) := by
  rw [← YMFlow.Lib.SUChart.ad_inner V⁻¹, YMFlow.Lib.SUChart.adSU_inv_adSU]

section Free

variable {b : ℕ} {L : ℕ+}

/-- The same link with another colour. -/
def mvT (p : FreeLinkT b L N) (β : LieIdx N) : FreeLinkT b L N := ⟨(p.1.1, β), p.2⟩

theorem mvT_mvT (p : FreeLinkT b L N) (β γ : LieIdx N) : mvT (mvT p β) γ = mvT p γ := rfl

theorem mvT_eq_iff (p q : FreeLinkT b L N) (β : LieIdx N) : mvT p β = q ↔ q.1.1 = p.1.1 ∧ q.1.2 = β := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1.symm h2.symm)

theorem sum_link (p : FreeLinkT b L N) (G : FreeLinkT b L N → ℝ) :
    ∑ q, (if q.1.1 = p.1.1 then G q else 0) = ∑ β, G (mvT p β) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun q _ => q.1.2) (fun β _ => mvT p β) (fun _ _ => Finset.mem_univ _)
    (fun β _ => by simp [mvT]) (fun q hq => ?_) (fun β _ => rfl) (fun q hq => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact (mvT_eq_iff _ _ _).2 ⟨hq, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [(mvT_eq_iff p q q.1.2).2 ⟨hq, rfl⟩]

theorem sum_link' (p : FreeLinkT b L N) (G : FreeLinkT b L N → ℝ) :
    ∑ q, (if p.1.1 = q.1.1 then G q else 0) = ∑ β, G (mvT p β) := by
  rw [← sum_link]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q.1.1 = p.1.1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

/-- The colour coefficients `⟨u_β, Ad_{g⁻¹} u_α⟩` of the adjoint action at the link of `p`. -/
def adC (g : Gauge (Torus L) N) (p : FreeLinkT b L N) (β : LieIdx N) : ℝ :=
  inner ℝ (lieBasis N β) (adSU (g p.1.1.1)⁻¹ (lieBasis N p.1.2))

/-- The matrix of the adjoint action of a fine gauge on the colours of each free link. -/
def adMat (g : Gauge (Torus L) N) : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ := fun p q =>
  if q.1.1 = p.1.1 then adC g p q.1.2 else 0

theorem adMat_mul_apply (g : Gauge (Torus L) N) (B : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ)
    (p p' : FreeLinkT b L N) : (adMat g * B : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ) p p' = ∑ β, adC g p β * B (mvT p β) p' := by
  rw [mul_apply]
  refine Eq.trans ?_ (sum_link p (fun q => adC g p q.1.2 * B q p'))
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [adMat]
  split_ifs <;> simp

theorem mul_adMat_transpose_apply (g : Gauge (Torus L) N) (B : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ)
    (p p' : FreeLinkT b L N) : (B * (adMat g)ᵀ : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ) p p' = ∑ β, B p (mvT p' β) * adC g p' β := by
  rw [mul_apply]
  refine Eq.trans ?_ (sum_link p' (fun q => B p q * adC g p' q.1.2))
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [transpose_apply, adMat]
  split_ifs <;> simp

theorem adC_sum (g : Gauge (Torus L) N) (p p' : FreeLinkT b L N) (h : p'.1.1 = p.1.1) :
    ∑ β, adC g p β * adC g p' β = if p.1.2 = p'.1.2 then 1 else 0 := by
  simp only [adC, h]
  rw [← Lib.SUChart.Colour.inner_basis, ← YMFlow.Lib.SUChart.ad_inner (g p.1.1.1)⁻¹, ← (lieBasis N).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [real_inner_comm (lieBasis N β) (adSU (g p.1.1.1)⁻¹ (lieBasis N p.1.2))]

theorem adMat_orth' (g : Gauge (Torus L) N) : adMat (b := b) g * (adMat g)ᵀ = 1 := by
  ext p p'
  rw [adMat_mul_apply]
  simp only [transpose_apply, adMat, mvT]
  by_cases he : p'.1.1 = p.1.1
  · simp only [he, if_true]
    rw [show (∑ β, adC g p β * adC g p' β) = _ from adC_sum g p p' he, one_apply]
    by_cases hα : p.1.2 = p'.1.2
    · have : p = p' := Subtype.ext (Prod.ext he.symm hα)
      simp [this]
    · have : p ≠ p' := fun h => hα (h ▸ rfl)
      simp [hα, this]
  · have hne : p ≠ p' := fun h => he (h ▸ rfl)
    have : ¬ p.1.1 = p'.1.1 := fun h => he h.symm
    simp [this, one_apply_ne hne]

theorem adMat_orth (g : Gauge (Torus L) N) : (adMat (b := b) g)ᵀ * adMat g = 1 := by
  ext q q'
  rw [mul_apply]
  simp only [transpose_apply, adMat, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases he : q'.1.1 = q.1.1
  · have h1 : ∀ p : FreeLinkT b L N, (if q'.1.1 = p.1.1 then (if q.1.1 = p.1.1 then
        adC g p q.1.2 * adC g p q'.1.2 else 0) else 0) =
        if q.1.1 = p.1.1 then adC g p q.1.2 * adC g p q'.1.2 else 0 := by
      intro p; by_cases hp : q.1.1 = p.1.1
      · simp only [hp, he.trans hp, if_true]
      · have : ¬ q'.1.1 = p.1.1 := fun h => hp (he.symm.trans h)
        simp only [hp, this, if_false]
    rw [Fintype.sum_congr _ _ h1, sum_link' q (fun p => adC g p q.1.2 * adC g p q'.1.2)]
    have h2 : ∀ α, adC g (mvT q α) q.1.2 * adC g (mvT q α) q'.1.2 =
        inner ℝ (adSU (g q.1.1.1)⁻¹⁻¹ (lieBasis N q.1.2)) (lieBasis N α) *
          inner ℝ (lieBasis N α) (adSU (g q.1.1.1)⁻¹⁻¹ (lieBasis N q'.1.2)) := by
      intro α
      simp only [adC, mvT]
      rw [inner_basis_adSU, inner_basis_adSU, real_inner_comm (lieBasis N α) (adSU _ (lieBasis N q'.1.2))]
    rw [Fintype.sum_congr _ _ h2, (lieBasis N).sum_inner_mul_inner, YMFlow.Lib.SUChart.ad_inner, Lib.SUChart.Colour.inner_basis, one_apply]
    by_cases hα : q.1.2 = q'.1.2
    · have : q = q' := Subtype.ext (Prod.ext he.symm hα)
      simp [this]
    · have : q ≠ q' := fun h => hα (h ▸ rfl)
      simp [hα, this]
  · have hne : q ≠ q' := fun h => he (h ▸ rfl)
    rw [one_apply_ne hne]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : q.1.1 = p.1.1
    · have : ¬ q'.1.1 = p.1.1 := fun h => he (h.trans hp.symm)
      simp [this]
    · simp [hp]

/-- `(R H Rᵀ)(p, p') = Σ_{β,β'} R_{pβ} H(p_β, p'_{β'}) R_{p'β'}`. -/
theorem adMat_conj_apply (g : Gauge (Torus L) N) (H : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ)
    (p p' : FreeLinkT b L N) :
    (adMat (b := b) g * H * (adMat g)ᵀ : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ) p p' =
      ∑ β, ∑ β', adC g p β * H (mvT p β) (mvT p' β') * adC g p' β' := by
  rw [Matrix.mul_assoc, adMat_mul_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_adMat_transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β' _ => ?_
  ring

/-- The colour trace on one link is invariant under `adMat`. -/
theorem link_trace_conj (g : Gauge (Torus L) N) (H : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ)
    (p : FreeLinkT b L N) :
    ∑ α, (adMat (b := b) g * H * (adMat g)ᵀ : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ) (mvT p α) (mvT p α) = ∑ α, H (mvT p α) (mvT p α) := by
  simp only [adMat_conj_apply, mvT_mvT]
  have h : ∀ β β', ∑ α, adC g (mvT p α) β * adC g (mvT p α) β' = if β = β' then 1 else 0 := by
    intro β β'
    have : ∀ α, adC g (mvT p α) β * adC g (mvT p α) β' =
        inner ℝ (adSU (g p.1.1.1)⁻¹⁻¹ (lieBasis N β)) (lieBasis N α) *
          inner ℝ (lieBasis N α) (adSU (g p.1.1.1)⁻¹⁻¹ (lieBasis N β')) := by
      intro α; simp only [adC, mvT]
      rw [inner_basis_adSU, inner_basis_adSU, real_inner_comm (lieBasis N α) (adSU _ (lieBasis N β'))]
    rw [Fintype.sum_congr _ _ this, (lieBasis N).sum_inner_mul_inner, YMFlow.Lib.SUChart.ad_inner, Lib.SUChart.Colour.inner_basis]
  calc ∑ α, ∑ β, ∑ β', adC g (mvT p α) β * H (mvT p β) (mvT p β') * adC g (mvT p α) β'
      = ∑ β, ∑ β', (∑ α, adC g (mvT p α) β * adC g (mvT p α) β') * H (mvT p β) (mvT p β') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        ring
    _ = ∑ β, H (mvT p β) (mvT p β) := by
        simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end Free

/-! ## The second derivative -/

theorem adSU_sum_atLink {Lf : ℕ+} (g : Gauge (Torus Lf) N) {k : ℕ} (es : Fin k → Link (Torus Lf))
    (Xs : Fin k → Lie N) (t : Fin k → ℝ) :
    (fun e => adSU (g e.1)⁻¹ (((0 : Field (Torus Lf) (Lie N)) + ∑ i, t i • atLink (es i) (Xs i)) e)) =
      (0 : Field (Torus Lf) (Lie N)) + ∑ i, t i • atLink (es i) (adSU (g (es i).1)⁻¹ (Xs i)) := by
  funext e
  simp only [zero_add, Finset.sum_apply, Pi.smul_apply]
  rw [show ∀ (s : Finset (Fin k)) (f : Fin k → Lie N), adSU (g e.1)⁻¹ (∑ i ∈ s, f i) =
      ∑ i ∈ s, adSU (g e.1)⁻¹ (f i) from fun s f => by
    induction s using Finset.induction_on with
    | empty => simp [YMFlow.Lib.SUChart.adSU_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, YMFlow.Lib.SUChart.adSU_add, ih]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [YMFlow.Lib.SUChart.adSU_smul]
  by_cases he : e = es i
  · subst he; simp [atLink]
  · simp [atLink, he, YMFlow.Lib.SUChart.adSU_zero]

theorem gauge_germ (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+}
    (hL : (Lf : ℕ) = K.b * Lc) (hN : 0 < N) {r : ℝ} (hr : 0 < r) (hr8 : 8 * r ≤ K.δ₀)
    (γ : Gauge (Torus Lc) N) (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N))
    (hU : ∀ e, absSU (U e) ≤ r) {k : ℕ} (es : Fin k → Link (Torus Lf)) (Xs : Fin k → Lie N) :
    (fun t : Fin k → ℝ => torusPhi K W0 (expMul ((0 : Field (Torus Lf) (Lie N)) +
        ∑ i, t i • atLink (es i) (Xs i)) (gaugeAct (gbar K.b Lc γ) U)) (gaugeAct γ V)) =ᶠ[𝓝 0]
      fun t => torusPhi K W0 (expMul ((0 : Field (Torus Lf) (Lie N)) +
        ∑ i, t i • atLink (es i) (adSU (gbar K.b Lc γ (es i).1)⁻¹ (Xs i))) U) V := by
  have hct : Continuous fun t : Fin k → ℝ => ∑ i, t i • atLink (es i) (Xs i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hev : ∀ᶠ t : Fin k → ℝ in 𝓝 0, ‖∑ i, t i • atLink (es i) (Xs i)‖ < r := by
    have h0 : Tendsto (fun t : Fin k → ℝ => ∑ i, t i • atLink (es i) (Xs i)) (𝓝 0) (𝓝 0) := by
      simpa using hct.tendsto 0
    exact h0.eventually (Metric.ball_mem_nhds 0 hr) |>.mono fun t ht => by simpa using ht
  filter_upwards [hev] with t ht
  rw [expMul_gaugeAct, adSU_sum_atLink]
  refine torusPhi_gauge K W0 hL hN γ _ V (a := 2 * r) (by linarith) fun e => ?_
  have h1 := YMFlow.Lib.Resolvent.absSU_mul hN
    (expSU (((0 : Field (Torus Lf) (Lie N)) + ∑ i, t i • atLink (es i)
      (adSU (gbar K.b Lc γ (es i).1)⁻¹ (Xs i))) e)) (U e)
  have h2 := YMFlow.Lib.SUChart.absSU_expSU_le hN
    (((0 : Field (Torus Lf) (Lie N)) + ∑ i, t i • atLink (es i) (adSU (gbar K.b Lc γ (es i).1)⁻¹ (Xs i))) e)
  have h3 : ‖((0 : Field (Torus Lf) (Lie N)) + ∑ i, t i • atLink (es i)
      (adSU (gbar K.b Lc γ (es i).1)⁻¹ (Xs i))) e‖ ≤ r := by
    have := congrFun (adSU_sum_atLink (gbar K.b Lc γ) es Xs t) e
    rw [← this, YMFlow.Lib.SUChart.norm_adSU, zero_add]
    exact (norm_le_pi_norm _ e).trans ht.le
  have h4 := hU e
  simp only [expMul]
  linarith

theorem dirDeriv_gauge (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+}
    (hL : (Lf : ℕ) = K.b * Lc) (hN : 0 < N) {r : ℝ} (hr : 0 < r) (hr8 : 8 * r ≤ K.δ₀)
    (γ : Gauge (Torus Lc) N) (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N))
    (hU : ∀ e, absSU (U e) ≤ r) {k : ℕ} (es : Fin k → Link (Torus Lf)) (Xs : Fin k → Lie N) :
    dirDeriv (fun A => torusPhi K W0 (expMul A (gaugeAct (gbar K.b Lc γ) U)) (gaugeAct γ V)) 0 es Xs =
      dirDeriv (fun A => torusPhi K W0 (expMul A U) V) 0 es (fun i => adSU (gbar K.b Lc γ (es i).1)⁻¹ (Xs i)) := by
  simp only [dirDeriv]
  rw [((gauge_germ K W0 hL hN hr hr8 γ V U hU es Xs).iteratedFDeriv ℝ k).eq_of_nhds]

/-- **`critHessT(γV, ḡU) = R critHessT(V, U) Rᵀ`**. -/
theorem critHessT_gauge (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+}
    (hL : (Lf : ℕ) = K.b * Lc) (hN : 0 < N) {r : ℝ} (hr : 0 < r) (hr8 : 8 * r ≤ K.δ₀)
    (γ : Gauge (Torus Lc) N) (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N))
    (hU : ∀ e, absSU (U e) ≤ r) (hC2 : ContDiffAt ℝ 2 (fun A => torusPhi K W0 (expMul A U) V) 0) :
    critHessT K W0 (gaugeAct γ V) (gaugeAct (gbar K.b Lc γ) U) =
      adMat (b := K.b) (gbar K.b Lc γ) * critHessT K W0 V U * (adMat (gbar K.b Lc γ))ᵀ := by
  ext p p'
  rw [adMat_conj_apply]
  unfold critHessT
  rw [dirDeriv_gauge K W0 hL hN hr hr8 γ V U hU]
  have e2 : (fun i => adSU (gbar K.b Lc γ ((![p.1.1, p'.1.1] : Fin 2 → Link (Torus Lf)) i).1)⁻¹
      ((![lieBasis N p.1.2, lieBasis N p'.1.2] : Fin 2 → Lie N) i)) =
      ![adSU (gbar K.b Lc γ p.1.1.1)⁻¹ (lieBasis N p.1.2), adSU (gbar K.b Lc γ p'.1.1.1)⁻¹ (lieBasis N p'.1.2)] := by
    funext i; fin_cases i <;> rfl
  rw [e2, YMFlow.Lib.Laplace.dirDeriv_two _ _ hC2, YMFlow.Lib.Misc.atLink_expand p.1.1,
    YMFlow.Lib.Misc.atLink_expand p'.1.1]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β' _ => ?_
  rw [YMFlow.Lib.Laplace.dirDeriv_two _ _ hC2]
  simp only [adC, mvT]
  ring

theorem re_conj {ι : Type} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ) (Z : Matrix ι ι ℂ) :
    (cx R * Z * (cx R)ᵀ).map Complex.re = R * Z.map Complex.re * Rᵀ := by
  ext i j
  rw [map_apply, conj_apply, Complex.re_sum]
  simp only [Complex.re_sum, Complex.re_ofReal_mul, mul_apply, transpose_apply, map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **`log 𝒞(γV, ḡU) = R log 𝒞(V, U) Rᵀ`**. -/
theorem logCfieldT_gauge (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+}
    (hL : (Lf : ℕ) = K.b * Lc) (hN : 0 < N) {r : ℝ} (hr : 0 < r) (hr8 : 8 * r ≤ K.δ₀)
    (γ : Gauge (Torus Lc) N) (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N))
    (hU : ∀ e, absSU (U e) ≤ r) (hC2 : ContDiffAt ℝ 2 (fun A => torusPhi K W0 (expMul A U) V) 0)
    {cH : ℝ} (hcH : 0 < cH) (hH : HessGeT (critHessT K W0 V U) cH) :
    logCfieldT K W0 (gaugeAct γ V) (gaugeAct (gbar K.b Lc γ) U) =
      adMat (b := K.b) (gbar K.b Lc γ) * logCfieldT K W0 V U * (adMat (gbar K.b Lc γ))ᵀ := by
  unfold logCfieldT
  rw [critHessT_gauge K W0 hL hN hr hr8 γ V U hU hC2,
    matHoloC_orth log_differentiableAt (Lib.Critical.critHessT_posDef K W0 V U hC2 hcH hH) (adMat_orth _) (adMat_orth' _),
    re_conj, Matrix.mul_neg, Matrix.neg_mul]

end YMFlow.M2.Proofs.FixedField.P1
