module

public import YMFlow.M2.Proofs.FixedField.S2.Slice
public import YMFlow.Lib.Taylor.Taylor13

/-!
# l.fixedfield, helper: additive coordinates at `B₀` in the chart at `exp(B₀)`

On the links of a finite set `S` containing the links of a slice,
`exp(B₀ + Σ_i t_i(X_i at e_i)) = exp(c(t)) exp(B₀)` near `t = 0`, with
`c(t)_l = log(exp(B₀_l + B(t)_l) exp(-B₀_l))` (`cmap`, through a global `C^k` logarithm `L`), so the slice of
`G ∘ exp` at `B₀` is `chart G S (exp B₀) ∘ c` (`eventually_slice_eq`). `Delta` is the inclusion–exclusion of a
function of `S → 𝔰𝔲(N)` over the links of `S`: its derivatives at `0` at the basis vectors are those of the function
when the links of the vectors cover `S`, and `0` otherwise (`Delta_basis`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology
open Filter Set

open YMFlow.Lib.SUChart (Mat expSU_neg_mul expSU_zero' lg lg_one mat_zero)
open YMFlow.Lib.Taylor (contDiff_m3 exp_mul_exp_neg iteratedFDeriv_comp_affine m3)

namespace YMFlow.M2.Proofs.FixedField.S2

open YMFlow

variable {N : ℕ}

/-! ## The slices -/

/-- The linear map `t ↦ (Σ_i t_i (X_i at e_i))_l`. -/
def bvecL {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (l : Link ℤ) : (Fin k → ℝ) →L[ℝ] Lie N :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (atLink (es i) (Xs i) l)

theorem bvecL_apply {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (l : Link ℤ) (t : Fin k → ℝ) :
    bvecL es Xs l t = (∑ i, t i • atLink (es i) (Xs i)) l := by
  simp [bvecL, Finset.sum_apply]

theorem norm_atLink_le (e l : Link ℤ) (X : Lie N) : ‖atLink e X l‖ ≤ ‖X‖ := by
  unfold atLink
  by_cases h : l = e
  · subst h; simp
  · simp [h]

theorem norm_bvecL_le {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1)
    (l : Link ℤ) : ‖bvecL es Xs l‖ ≤ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg k) fun t => ?_
  rw [bvecL_apply, Finset.sum_apply]
  calc ‖∑ i, (t i • atLink (es i) (Xs i)) l‖ ≤ ∑ i, ‖(t i • atLink (es i) (Xs i)) l‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, ‖t‖ := Finset.sum_le_sum fun i _ => by
        rw [Pi.smul_apply, norm_smul]
        calc ‖t i‖ * ‖atLink (es i) (Xs i) l‖ ≤ ‖t‖ * 1 :=
              mul_le_mul (norm_le_pi_norm t i) ((norm_atLink_le _ _ _).trans (hX i)) (norm_nonneg _)
                (norm_nonneg _)
          _ = ‖t‖ := mul_one _
    _ = k * ‖t‖ := by simp

/-- `t ↦ (0, B(t)_l, 0)`. -/
def Pl {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (l : Link ℤ) :
    (Fin k → ℝ) →L[ℝ] Lie N × Lie N × Lie N :=
  (0 : (Fin k → ℝ) →L[ℝ] Lie N).prod ((bvecL es Xs l).prod 0)

theorem Pl_apply {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (l : Link ℤ) (t : Fin k → ℝ) :
    Pl es Xs l t = (0, bvecL es Xs l t, 0) := rfl

theorem norm_Pl_le {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1)
    (l : Link ℤ) : ‖Pl es Xs l‖ ≤ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg k) fun t => ?_
  simp only [Pl_apply, Prod.norm_def, norm_zero]
  have h := (bvecL es Xs l).le_of_opNorm_le (norm_bvecL_le es Xs hX l) t
  exact max_le (by positivity) (max_le h (by positivity))

/-- The coordinates `c(t)_l = log(exp(B₀_l + B(t)_l) exp(-B₀_l))` on the links of `S`. -/
def cmap (L : Mat N → Lie N) (S : Finset (Link ℤ)) (B₀ : Field ℤ (Lie N)) {k : ℕ} (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) (t : Fin k → ℝ) : S → Lie N :=
  fun l => L (m3 N ((B₀ l.1, B₀ l.1, 0) + Pl es Xs l.1 t))

theorem m3_b_b (b : Lie N) : m3 N (b, b, 0) = 1 := by
  unfold m3
  simp only [mat_zero, NormedSpace.exp_zero, mul_one]
  exact exp_mul_exp_neg _

theorem cmap_zero {L : Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : Mat N), L M = lg N M) (S : Finset (Link ℤ))
    (B₀ : Field ℤ (Lie N)) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    cmap L S B₀ es Xs 0 = 0 := by
  funext l
  simp only [cmap, map_zero, add_zero, m3_b_b, hL.self_of_nhds, lg_one]
  rfl

theorem contDiff_cmap {L : Mat N → Lie N} {j : WithTop ℕ∞} (hLc : ContDiff ℝ j L) (S : Finset (Link ℤ))
    (B₀ : Field ℤ (Lie N)) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    ContDiff ℝ j (cmap L S B₀ es Xs) :=
  contDiff_pi.2 fun l => hLc.comp (contDiff_m3.comp (contDiff_const.add (Pl es Xs l.1).contDiff))

/-- **The slice of `G ∘ exp` at `B₀` in the chart at `exp(B₀)`.** -/
theorem eventually_slice_eq {L : Mat N → Lie N} {δ₁ : ℝ}
    (hball : ∀ p ∈ Metric.ball (0 : Lie N × Lie N × Lie N) δ₁,
      expSU (L (m3 N p)) = expSU p.2.1 * expSU p.2.2 * expSU (-p.1))
    (G : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (B₀ : Field ℤ (Lie N)) (hB₀ : ∀ l ∈ S, ‖B₀ l‖ < δ₁ / 2)
    {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (hes : ∀ i, es i ∈ S) :
    ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), G (expField (B₀ + ∑ i, t i • atLink (es i) (Xs i))) =
      chart G S (expField B₀) (cmap L S B₀ es Xs t) := by
  have hsmall : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ l ∈ S, ‖bvecL es Xs l t‖ < δ₁ / 2 := by
    rw [eventually_all_finset]
    intro l hl
    have ht : Tendsto (fun t => ‖bvecL es Xs l t‖) (𝓝 (0 : Fin k → ℝ)) (𝓝 0) := by
      have := (continuous_norm.comp (bvecL es Xs l).continuous).tendsto 0
      rw [Function.comp_apply, map_zero, norm_zero] at this
      exact this
    exact ht.eventually_lt_const (by linarith [hB₀ l hl, norm_nonneg (B₀ l)])
  filter_upwards [hsmall] with t ht
  unfold chart
  congr 1
  funext e
  simp only [expField, expMul, extendZero, Pi.add_apply]
  by_cases he : e ∈ S
  · rw [dif_pos he]
    have hp : (B₀ e, B₀ e, (0 : Lie N)) + Pl es Xs e t ∈ Metric.ball (0 : Lie N × Lie N × Lie N) δ₁ := by
      rw [Pl_apply, Metric.mem_ball, dist_zero_right]
      simp only [Prod.mk_add_mk, add_zero, Prod.norm_def, norm_zero]
      have h1 := hB₀ e he
      have h2 := ht e he
      have h3 : ‖B₀ e + bvecL es Xs e t‖ < δ₁ := (norm_add_le _ _).trans_lt (by linarith)
      have hδ : 0 < δ₁ := by linarith [norm_nonneg (B₀ e)]
      exact max_lt (by linarith) (max_lt h3 hδ)
    have h := hball _ hp
    simp only [cmap]
    rw [h]
    simp only [Pl_apply, Prod.fst_add, Prod.snd_add, add_zero, bvecL_apply]
    rw [expSU_zero', mul_one, mul_assoc, expSU_neg_mul, mul_one]
  · rw [dif_neg he, expSU_zero', one_mul]
    congr 1
    have h0 : (∑ i, t i • atLink (es i) (Xs i)) e = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : e ≠ es i := fun h => he (h ▸ hes i)
      simp [atLink, hne]
    rw [h0, add_zero]

/-! ## Inclusion–exclusion over the links -/

/-- `Δg(w) = Σ_{U ⊆ S} (-1)^{|U|} g(w with the links of U killed)`. -/
def Delta (S : Finset (Link ℤ)) (g : (S → Lie N) → ℝ) (w : S → Lie N) : ℝ :=
  ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card • g (killS S U w)

theorem contDiffAt_kill {S : Finset (Link ℤ)} {g : (S → Lie N) → ℝ} {j : ℕ} (hg : ContDiffAt ℝ j g 0)
    (U : Finset (Link ℤ)) : ContDiffAt ℝ j (fun w => g (killS S U w)) 0 := by
  have h1 : ContDiffAt ℝ j g (killS S U 0) := by rw [map_zero]; exact hg
  exact h1.comp 0 (killS S U).contDiff.contDiffAt

theorem contDiffAt_Delta {S : Finset (Link ℤ)} {g : (S → Lie N) → ℝ} {j : ℕ} (hg : ContDiffAt ℝ j g 0) :
    ContDiffAt ℝ j (Delta S g) 0 := by
  unfold Delta
  refine ContDiffAt.sum fun U _ => ?_
  exact (contDiffAt_kill hg U).const_smul _

theorem iteratedFDeriv_kill {S : Finset (Link ℤ)} {g : (S → Lie N) → ℝ} {j : ℕ} (hg : ContDiffAt ℝ j g 0)
    (U : Finset (Link ℤ)) (v : Fin j → (S → Lie N)) :
    iteratedFDeriv ℝ j (fun w => g (killS S U w)) 0 v = iteratedFDeriv ℝ j g 0 (fun i => killS S U (v i)) := by
  have h0 : ContDiffAt ℝ j g (0 + killS S U 0) := by simpa using hg
  have := iteratedFDeriv_comp_affine (p := 0) (killS S U) (x := 0) h0
  simp only [zero_add] at this
  rw [this]
  simp

/-- **The derivatives of `Δg` at the basis vectors.** -/
theorem Delta_basis {S : Finset (Link ℤ)} {g : (S → Lie N) → ℝ} {j : ℕ} (hg : ContDiffAt ℝ j g 0)
    (l : Fin j → S) (α : Fin j → LieIdx N) :
    iteratedFDeriv ℝ j (Delta S g) 0 (fun i => Pi.single (l i) (lieBasis N (α i))) =
      if S ⊆ Finset.univ.image (fun i => (l i).1) then
        iteratedFDeriv ℝ j g 0 (fun i => Pi.single (l i) (lieBasis N (α i)))
      else 0 := by
  set L := Finset.univ.image (fun i => (l i).1) with hL
  have hsum : iteratedFDeriv ℝ j (Delta S g) 0 =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card • iteratedFDeriv ℝ j (fun w => g (killS S U w)) 0 := by
    unfold Delta
    rw [iteratedFDeriv_fun_sum_apply (f := fun U w => (-1 : ℝ) ^ U.card • g (killS S U w))
      fun U _ => (contDiffAt_kill hg U).const_smul _]
    refine Finset.sum_congr rfl fun U _ => ?_
    exact iteratedFDeriv_const_smul_apply' (contDiffAt_kill hg U)
  rw [hsum, sum_apply]
  have hterm : ∀ U ∈ S.powerset, ((-1 : ℝ) ^ U.card • iteratedFDeriv ℝ j (fun w => g (killS S U w)) 0)
      (fun i => Pi.single (l i) (lieBasis N (α i))) =
      (if Disjoint U L then (-1 : ℝ) ^ U.card else 0) *
        iteratedFDeriv ℝ j g 0 (fun i => Pi.single (l i) (lieBasis N (α i))) := by
    intro U _
    rw [smul_apply, iteratedFDeriv_kill hg U, smul_eq_mul]
    simp only [killS_single]
    by_cases hd : Disjoint U L
    · rw [if_pos hd]
      congr 2
      funext i
      have hi : (l i).1 ∉ U := fun h =>
        Finset.disjoint_left.1 hd h (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      rw [if_neg hi]
    · rw [if_neg hd, zero_mul]
      obtain ⟨x, hxU, hxL⟩ := Finset.not_disjoint_iff.1 hd
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hxL
      have hz : (fun i => if (l i).1 ∈ U then (0 : S → Lie N) else Pi.single (l i) (lieBasis N (α i))) i = 0 := by
        simp only; rw [if_pos (hi ▸ hxU)]
      rw [ContinuousMultilinearMap.map_coord_zero _ i hz, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_powerset_disjoint]
  split_ifs <;> simp

end YMFlow.M2.Proofs.FixedField.S2
