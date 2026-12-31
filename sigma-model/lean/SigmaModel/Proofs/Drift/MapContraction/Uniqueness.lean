module

public import SigmaModel.Proofs.Drift.MapContraction.Initial
public import SigmaModel.Proofs.Drift.MapContraction.MatchJets

/-!
# DriftMapContraction, L2283–L2286 and L2304–L2308

Two matched trajectories with the same microscopic form and corrections have
the same normalized coefficients. The proof uses uniqueness of the plane limit
and coefficient comparison in the scalar affine normalization.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapContraction

private theorem affine_summable {h : ℝ} {κ : Lattice → ℝ} (hh : 0 < h)
    (hκ : Summable fun x => |κ x| * Real.exp (h * ∑ i, |(x i : ℝ)|)) :
    Summable (fun x => (x 0 : ℝ) ^ 2 * κ x) := by
  apply (hκ.mul_left (2 / h ^ 2)).of_norm_bounded
  intro x
  have h₀ : |(x 0 : ℝ)| ≤ ∑ i, |(x i : ℝ)| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (x i : ℝ)) (Finset.mem_univ (0 : Fin 2))
  have hv : (h * |(x 0 : ℝ)|) ^ 2 / 2 ≤ Real.exp (h * |(x 0 : ℝ)|) := by
    simpa using Real.pow_div_factorial_le_exp (h * |(x 0 : ℝ)|) (by positivity) 2
  have hm : (x 0 : ℝ) ^ 2 ≤ (2 / h ^ 2) * Real.exp (h * ∑ i, |(x i : ℝ)|) := by
    calc
      _ = (2 / h ^ 2) * ((h * |(x 0 : ℝ)|) ^ 2 / 2) := by
        rw [mul_pow, sq_abs]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hv.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₀ hh.le))) (by positivity)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans_eq (by ring)

private theorem affine_add_mul {κ k : Lattice → ℝ} (a : ℝ)
    (hκ : Summable (fun x => (x 0 : ℝ) ^ 2 * κ x))
    (hk : Summable (fun x => (x 0 : ℝ) ^ 2 * k x)) :
    driftAffine (fun x => κ x + a * k x) = driftAffine κ + a * driftAffine k := by
  unfold driftAffine
  have he (x : Lattice) : (x 0 : ℝ) ^ 2 * (κ x + a * k x) =
      (x 0 : ℝ) ^ 2 * κ x + a * ((x 0 : ℝ) ^ 2 * k x) := by ring
  rw [tsum_congr he, hκ.tsum_add (hk.mul_left a), tsum_mul_left]
  ring

private theorem normalized_scalar_eq {d : ℕ} {h : ℝ} (hh : 0 < h)
    {T U : DriftSeries d Lattice} (hT : IsDriftJetLocal h T) (hU : IsDriftJetLocal h U)
    (j : Fin 3) {a b : ℝ} (h₀T : driftAffine (T.K 0 0) = 1)
    (h₀U : driftAffine (U.K 0 0) = 1)
    (hTj : driftAffine (T.K j 0) = 0) (hUj : driftAffine (U.K j 0) = 0)
    (he : ∀ x y, T.K j x y + a * T.K 0 x y = U.K j x y + b * U.K 0 x y) :
    a = b := by
  have h := congrArg driftAffine (funext fun y => he 0 y)
  rw [affine_add_mul a (affine_summable hh (row_weighted hT j))
      (affine_summable hh (row_weighted hT 0)),
    affine_add_mul b (affine_summable hh (row_weighted hU j))
      (affine_summable hh (row_weighted hU 0)), h₀T, h₀U, hTj, hUj] at h
  simpa using h

private theorem matching_scalar_entry {d : ℕ} (hd : 0 < d)
    {T : DriftSeries d Lattice} {M : ℝ → DriftTensors d Lattice} {α ζ : ℝ}
    (hM : DriftMapMatches M T α ζ) (x y : Lattice) (j : Fin 3) :
    iteratedDeriv j.val (fun t => (M t).K x y) 0 =
      j.val.factorial *
        (![T.K 0 x y, T.K 1 x y + α * T.K 0 x y, T.K 2 x y + ζ * T.K 0 x y] j) := by
  let w : Fin 2 → Amb d := fun _ => EuclideanSpace.single ⟨0, hd⟩ 1
  have hw : ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : Amb d)‖ = 1 := by simp
  have hm := hM 2 (Or.inl rfl) ![x, y] w j.val j.isLt
  simp only [DriftTensors.entry, Matrix.cons_val_zero, Matrix.cons_val_one, w,
    real_inner_self_eq_norm_sq, hw, one_pow, mul_one, DriftSeries.eval, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul] at hm
  rw [hm]
  simpa only [add_assoc] using coupling_jet (T.K 0 x y) (T.K 1 x y) (T.K 2 x y) α ζ j

private theorem matching_quartic_entry {d : ℕ}
    {T : DriftSeries d Lattice} {M : ℝ → DriftTensors d Lattice} {α ζ : ℝ}
    (hM : DriftMapMatches M T α ζ) (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) (j : Fin 2) :
    iteratedDeriv j.val (fun t => (M t).F I w) 0 = ![T.F 0 I w, T.F 1 I w + α * T.F 0 I w] j := by
  have hm := hM 4 (Or.inr (Or.inl rfl)) I w j.val j.isLt
  simp only [DriftTensors.entry, DriftSeries.eval, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    pow_zero, one_mul] at hm
  rw [hm]
  have he := coupling_jet (T.F 0 I w) (T.F 1 I w) 0 α ζ (j.castLE (by decide))
  fin_cases j <;> simp_all

private theorem same_plane_map {d : ℕ} (hd : 0 < d)
    {φ : ℝ → ℝ} {L : ℕ} [NeZero L] {T M N : DriftTensors d Lattice} {t : ℝ}
    (hM : IsDriftPlaneMap φ L T t M) (hN : IsDriftPlaneMap φ L T t N) : M = N := by
  have he (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) (I : Fin m → Lattice) (w : Fin m → Amb d) :=
    tendsto_nhds_unique (hM m hm I w) (hN m hm I w)
  have hK : M.K = N.K := by
    funext x y
    let w : Fin 2 → Amb d := fun _ => EuclideanSpace.single ⟨0, hd⟩ 1
    have hw : ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : Amb d)‖ = 1 := by simp
    simpa [DriftTensors.entry, w, real_inner_self_eq_norm_sq, hw] using
      he 2 (Or.inl rfl) ![x, y] w
  have hF : M.F = N.F := funext fun I => funext fun w => he 4 (Or.inr (Or.inl rfl)) I w
  have hG : M.G = N.G := funext fun I => funext fun w => he 6 (Or.inr (Or.inr rfl)) I w
  cases M
  cases N
  cases hK
  cases hF
  cases hG
  rfl

private theorem matching_unique {d : ℕ} (hd : 0 < d) {h : ℝ} (hh : 0 < h)
    {T U : DriftSeries d Lattice} {M N : ℝ → DriftTensors d Lattice} {α ζ β η : ℝ}
    (hM : DriftMapMatches M T α ζ) (hN : DriftMapMatches N U β η) (he : M =ᶠ[𝓝 0] N)
    (hT : IsDriftJetLocal h T) (hU : IsDriftJetLocal h U)
    (hT₀ : driftAffine (T.K 0 0) = 1) (hU₀ : driftAffine (U.K 0 0) = 1)
    (hT₁ : driftAffine (T.K 1 0) = 0) (hU₁ : driftAffine (U.K 1 0) = 0)
    (hT₂ : driftAffine (T.K 2 0) = 0) (hU₂ : driftAffine (U.K 2 0) = 0) :
    T = U ∧ α = β ∧ ζ = η := by
  have hK (x y : Lattice) (j : Fin 3) :
      (![T.K 0 x y, T.K 1 x y + α * T.K 0 x y, T.K 2 x y + ζ * T.K 0 x y] j) =
      (![U.K 0 x y, U.K 1 x y + β * U.K 0 x y, U.K 2 x y + η * U.K 0 x y] j) := by
    have hEq : (fun t => (M t).K x y) =ᶠ[𝓝 0] (fun t => (N t).K x y) :=
      he.mono fun _ ht => congrArg (fun A : DriftTensors d Lattice => A.K x y) ht
    have hdEq := hEq.iteratedDeriv_eq j.val
    rw [matching_scalar_entry hd hM, matching_scalar_entry hd hN] at hdEq
    exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero j.val) hdEq
  have hK₀ (x y : Lattice) : T.K 0 x y = U.K 0 x y := hK x y 0
  have hK₁ (x y : Lattice) : T.K 1 x y + α * T.K 0 x y = U.K 1 x y + β * U.K 0 x y :=
    hK x y 1
  have hK₂ (x y : Lattice) : T.K 2 x y + ζ * T.K 0 x y = U.K 2 x y + η * U.K 0 x y :=
    hK x y 2
  have hα := normalized_scalar_eq hh hT hU 1 hT₀ hU₀ hT₁ hU₁ hK₁
  have hζ := normalized_scalar_eq hh hT hU 2 hT₀ hU₀ hT₂ hU₂ hK₂
  have hk (x y : Lattice) (j : Fin 3) : T.K j x y = U.K j x y := by
    fin_cases j
    · exact hK₀ x y
    · change T.K 1 x y = U.K 1 x y
      simpa only [hα, hK₀, add_left_inj] using hK₁ x y
    · change T.K 2 x y = U.K 2 x y
      simpa only [hζ, hK₀, add_left_inj] using hK₂ x y
  have hf (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) (j : Fin 2) :
      (![T.F 0 I w, T.F 1 I w + α * T.F 0 I w] j) =
      (![U.F 0 I w, U.F 1 I w + β * U.F 0 I w] j) := by
    have hEq : (fun t => (M t).F I w) =ᶠ[𝓝 0] (fun t => (N t).F I w) :=
      he.mono fun _ ht => congrArg (fun A : DriftTensors d Lattice => A.F I w) ht
    rw [← matching_quartic_entry hM, ← matching_quartic_entry hN]
    exact hEq.iteratedDeriv_eq j.val
  have hF₀ (I w) : T.F 0 I w = U.F 0 I w := hf I w 0
  have hF₁ (I w) : T.F 1 I w = U.F 1 I w := by
    have h : T.F 1 I w + α * T.F 0 I w = U.F 1 I w + β * U.F 0 I w := hf I w 1
    simpa only [hα, hF₀, add_left_inj] using h
  have hg (I : Fin 6 → Lattice) (w : Fin 6 → Amb d) : T.G I w = U.G I w := by
    have e := he.eq_of_nhds
    have hm := hM 6 (Or.inr (Or.inr rfl)) I w 0 (by decide)
    have hn := hN 6 (Or.inr (Or.inr rfl)) I w 0 (by decide)
    simp only [iteratedDeriv_zero, DriftTensors.entry, DriftSeries.eval,
      driftCoupling, mul_zero, pow_two, add_zero, one_mul] at hm hn
    exact hm.symm.trans ((congrArg (fun A : DriftTensors d Lattice => A.G I w) e).trans hn)
  refine ⟨?_, hα, hζ⟩
  have eK : T.K = U.K := funext fun j => funext fun x => funext fun y => hk x y j
  have eF : T.F = U.F := by
    funext j I w
    fin_cases j
    · exact hF₀ I w
    · exact hF₁ I w
  have eG : T.G = U.G := funext fun I => funext fun w => hg I w
  cases T
  cases U
  cases eK
  cases eF
  cases eG
  rfl

theorem trajectory_scalars_unique {d : ℕ} (hd : 0 < d) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {κ κ' : ℕ → Lattice → ℝ} {a a' : ℕ → PolyCoef} {T U : ℕ → DriftSeries d Lattice}
    {M N : ℕ → ℝ → DriftTensors d Lattice} {α ζ β η : ℕ → ℝ}
    (hM : IsDriftMapTrajectory φ L κ a T M α ζ)
    (hN : IsDriftMapTrajectory φ L κ' a' U N β η)
    (hT : ∀ i, IsDriftJetLocal h (T i)) (hU : ∀ i, IsDriftJetLocal h (U i))
    (hκ : κ 0 = κ' 0) (ha : a 0 = a' 0) :
    α = β ∧ ζ = η := by
  have hStep (i : ℕ) (hEq : T i = U i) : T (i + 1) = U (i + 1) ∧ α i = β i ∧ ζ i = η i := by
    obtain ⟨_, _, _, _, _, ⟨r, hr, hrM⟩, hmatchM⟩ := hM i
    obtain ⟨_, _, _, _, _, ⟨s, hs, hsN⟩, hmatchN⟩ := hN i
    have he : M i =ᶠ[𝓝 0] N i := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (lt_min hr hs)) (lt_min hr hs)] with t ht
      have ht' : |t| < min r s := abs_lt.mpr ht
      apply same_plane_map hd (hrM t (ht'.trans_le (min_le_left _ _)))
      exact hEq.symm ▸ hsN t (ht'.trans_le (min_le_right _ _))
    exact matching_unique hd hh hmatchM.1 hmatchN.1 he (hT (i + 1)) (hU (i + 1))
      (hM (i + 1)).2.2.1 (hN (i + 1)).2.2.1
      (hM (i + 1)).2.2.2.1 (hN (i + 1)).2.2.2.1
      (hM (i + 1)).2.2.2.2.1 (hN (i + 1)).2.2.2.2.1
  have hTout (i : ℕ) : T i = U i := by
    induction i with
    | zero =>
      exact energyJet_unique hd hh (hT 0) (hU 0) ((hκ ▸ ha ▸ (hM 0).1)) (hN 0).1
    | succ i ih => exact (hStep i ih).1
  exact ⟨funext fun i => (hStep i (hTout i)).2.1, funext fun i => (hStep i (hTout i)).2.2⟩

end SigmaModel.DriftMapContraction
