module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Volume
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08

/-!
# YMFlow.Lib.Misc.Misc09

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.F2_2.Smooth`
- `YMFlow.M1.Proofs.F2_6.Bounds`
- `YMFlow.M1.Proofs.F2_6.Simplex`
- `YMFlow.M1.Proofs.Fluctuation.MatT`
- `YMFlow.M1.Proofs.GaussCompare.Terms`
- `YMFlow.M1.Proofs.Hessian.Meas`
- `YMFlow.M1.Proofs.Byparts.Meas`
- `YMFlow.M1.Proofs.Hinv.Gauge`
- `YMFlow.M1.Proofs.Joint.Chain`
- `YMFlow.M1.Proofs.KmStrip.Quad`
- `YMFlow.M1.Proofs.Legendre.Algebra`
- `YMFlow.M1.Proofs.Legendre.Pointwise`
- `YMFlow.M1.Proofs.LinkRP.Plaq`
- `YMFlow.M1.Proofs.ManySteps.Meas`
- `YMFlow.M1.Proofs.Normal.Form`
- `YMFlow.M1.Proofs.Normal.Quad`
- `YMFlow.M1.Proofs.Normal.Symb`
- `YMFlow.M1.Proofs.SU.Decomp`
- `YMFlow.M1.Proofs.Sbar.Transport`
- `YMFlow.M1.Proofs.Stability.Conj`
- `YMFlow.M2.Proofs.KmAll.Holo`
- `YMFlow.M2.Proofs.SmallBall.Noise`
- `YMFlow.M1.Proofs.CubeGauge.Dirac`
- `YMFlow.M1.Proofs.Byparts.Weight`
- `YMFlow.M1.Proofs.Chessboard.Concrete`
- `YMFlow.M1.Proofs.CondLaw.Disint`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open Metric Function

/-- The telescoping estimate. -/
theorem telescope {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hf : Facts.IsSepHolo f U) {z : Fin d → ℂ} {δ η : ℝ} (hη : 0 ≤ η)
    (hδ : ∀ y ∈ ball z δ, y ∈ U ∧ ∀ k, ‖Facts.pderiv k f y - Facts.pderiv k f z‖ ≤ η)
    {h : Fin d → ℂ} (hh : ‖h‖ < δ) (S : Finset (Fin d)) :
    ‖f (z + cut S h) - f z - ∑ k ∈ S, Facts.pderiv k f z * h k‖ ≤ S.card * η * ‖h‖ := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (norm_nonneg _) hh
  induction S using Finset.induction_on with
  | empty =>
    have : cut (∅ : Finset (Fin d)) h = 0 := by ext k; simp [cut]
    simp [this]
  | insert a S ha ih =>
    set y : Fin d → ℂ := z + cut S h with hy
    have hya : y a = z a := by simp [hy, cut, ha]
    have hcut : z + cut (insert a S) h = update y a (z a + h a) := by
      rw [cut_insert ha, ← add_assoc, ← hy, ← hya, ← update_self_add y a (h a)]
    have hyb : ∀ t : ℂ, ‖t - z a‖ ≤ ‖h a‖ → update y a t ∈ ball z δ := by
      intro t ht
      rw [mem_ball, dist_pi_lt_iff hδ0]
      intro k
      rw [dist_eq_norm]
      by_cases hk : k = a
      · subst hk
        simp only [update_self]
        exact lt_of_le_of_lt (ht.trans (norm_le_pi_norm h k)) hh
      · rw [update_of_ne hk]
        have : y k - z k = cut S h k := by simp [hy]
        rw [this]
        exact lt_of_le_of_lt (norm_cut_le S h k) hh
    set A : ℂ := Facts.pderiv a f z with hA
    let g : ℂ → ℂ := fun t => f (update y a t)
    have hder : ∀ t : ℂ, ‖t - z a‖ ≤ ‖h a‖ →
        HasDerivAt (fun t => g t - A * t) (Facts.pderiv a f (update y a t) - A) t := by
      intro t ht
      have hU : update y a t ∈ U := (hδ _ (hyb t ht)).1
      have hdg : DifferentiableAt ℂ g t := by
        simpa [g, update_idem] using hf.2 _ hU a
      have hdgt : HasDerivAt g (Facts.pderiv a f (update y a t)) t := by
        rw [pderiv_update]; exact hdg.hasDerivAt
      exact (hdgt.sub ((hasDerivAt_id' t).const_mul A)).congr_deriv (by ring)
    have hmvt := (convex_closedBall (z a) ‖h a‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => g t - A * t) (f' := fun t => Facts.pderiv a f (update y a t) - A) (C := η)
      (fun t ht => (hder t (by simpa [dist_eq_norm] using ht)).hasDerivWithinAt)
      (fun t ht => (hδ _ (hyb t (by simpa [dist_eq_norm] using ht))).2 a)
      (x := z a) (y := z a + h a) (mem_closedBall_self (norm_nonneg _)) (by simp)
    have e1 : g (z a + h a) = f (z + cut (insert a S) h) := by rw [hcut]
    have e2 : g (z a) = f y := by simp [g, ← hya]
    have e3 : (z a + h a) - z a = h a := by ring
    simp only [e1, e2, e3] at hmvt
    have hha : η * ‖h a‖ ≤ η * ‖h‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm h a) hη
    have hsum := Finset.sum_insert (f := fun k => Facts.pderiv k f z * h k) ha
    rw [hsum, Finset.card_insert_of_notMem ha]
    have key : f (z + cut (insert a S) h) - f z -
        (Facts.pderiv a f z * h a + ∑ k ∈ S, Facts.pderiv k f z * h k) =
        ((f (z + cut (insert a S) h) - A * (z a + h a)) - (f y - A * z a)) +
          (f (z + cut S h) - f z - ∑ k ∈ S, Facts.pderiv k f z * h k) := by
      rw [← hy]; rw [hA]; ring
    rw [key]
    calc _ ≤ ‖(f (z + cut (insert a S) h) - A * (z a + h a)) - (f y - A * z a)‖ +
          ‖f (z + cut S h) - f z - ∑ k ∈ S, Facts.pderiv k f z * h k‖ := norm_add_le _ _
      _ ≤ η * ‖h a‖ + S.card * η * ‖h‖ := add_le_add hmvt ih
      _ ≤ ((S.card + 1 : ℕ) : ℝ) * η * ‖h‖ := by push_cast; nlinarith

/-- A separately holomorphic function on an open set is complex differentiable. -/
theorem hasFDerivAt_sepHolo {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hf : Facts.IsSepHolo f U) (hp : ∀ k, Facts.IsSepHolo (Facts.pderiv k f) U)
    {z : Fin d → ℂ} (hz : z ∈ U) :
    HasFDerivAt f (∑ k, Facts.pderiv k f z • (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ))
      z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set η : ℝ := c / (d + 1) with hηdef
  have hη : 0 < η := by positivity
  have hev : ∀ᶠ y in nhds z, y ∈ U ∧ ∀ k, ‖Facts.pderiv k f y - Facts.pderiv k f z‖ ≤ η := by
    refine (hU.eventually_mem hz).and ?_
    rw [Filter.eventually_all]
    intro k
    have := ((hp k).1.continuousAt (hU.mem_nhds hz)).eventually (closedBall_mem_nhds _ hη)
    filter_upwards [this] with y hy
    simpa [dist_eq_norm] using hy
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) hδ] with h hh
  have hh' : ‖h‖ < δ := by simpa using hh
  have hcut : cut Finset.univ h = h := by ext k; simp [cut]
  have := telescope hf hη.le hball hh' Finset.univ
  rw [hcut] at this
  have hL : (∑ k, Facts.pderiv k f z • (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ)) h =
      ∑ k, Facts.pderiv k f z * h k := by
    simp
  rw [hL]
  refine this.trans ?_
  simp only [Finset.card_univ, Fintype.card_fin]
  have : (d : ℝ) * η ≤ c := by
    rw [hηdef, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [norm_nonneg h]

theorem contDiffOn_nat {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U) :
    ∀ (n : ℕ) (f : (Fin d → ℂ) → ℂ), Facts.IsSepHolo f U → ContDiffOn ℂ n f U := by
  intro n
  induction n with
  | zero => intro f hf; exact contDiffOn_zero.2 hf.1
  | succ n ih =>
    intro f hf
    have hp := fun k => isSepHolo_pderiv hU hf k
    have hfd : ∀ z ∈ U, (∑ k, Facts.pderiv k f z •
        (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ)) = fderiv ℂ f z :=
      fun z hz => (hasFDerivAt_sepHolo hU hf hp hz).fderiv.symm
    have hn : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hn]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).2 ⟨?_, ?_, ?_⟩
    · exact fun z hz => (hasFDerivAt_sepHolo hU hf hp hz).differentiableAt.differentiableWithinAt
    · intro h; exact absurd h (by simp)
    · refine ContDiffOn.congr ?_ (fun z hz => (hfd z hz).symm)
      exact ContDiffOn.sum fun k _ => (ih _ (hp k)).smul contDiffOn_const

theorem contDiffOn_sepHolo {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hf : Facts.IsSepHolo f U) : ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f U :=
  contDiffOn_infty.2 fun n => contDiffOn_nat hU n f hf

theorem isSepHolo_iterate {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U) (i : Fin d) (m : ℕ) :
    ∀ g : (Fin d → ℂ) → ℂ, Facts.IsSepHolo g U → Facts.IsSepHolo ((Facts.pderiv i)^[m] g) U := by
  induction m with
  | zero => intro g hg; simpa using hg
  | succ m ih =>
    intro g hg
    rw [iterate_succ_apply']
    exact isSepHolo_pderiv hU (ih g hg) i

theorem isSepHolo_foldr {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U) (γ : Fin d → ℕ)
    {f : (Fin d → ℂ) → ℂ} (hf : Facts.IsSepHolo f U) (l : List (Fin d)) :
    Facts.IsSepHolo (l.foldr (fun i g => (Facts.pderiv i)^[γ i] g) f) U := by
  induction l with
  | nil => simpa using hf
  | cons i l ih => exact isSepHolo_iterate hU i (γ i) _ ih

theorem isSepHolo_pderivMulti {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U) (γ : Fin d → ℕ)
    {f : (Fin d → ℂ) → ℂ} (hf : Facts.IsSepHolo f U) :
    Facts.IsSepHolo (Facts.pderivMulti γ f) U :=
  isSepHolo_foldr hU γ hf _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace MeasureTheory Function Set
open scoped Matrix.Norms.Frobenius
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
theorem norm_conv_le_of_right (X Z : 𝔸) (hU : ∀ (u : ℝ) (A : 𝔸), ‖A * exp (u • X)‖ ≤ ‖A‖)
    {f : ℝ → 𝔸} {c : ℝ} (k : ℕ) {m : ℝ} (hm : 0 ≤ m)
    (hfb : ∀ v ∈ Icc (0 : ℝ) m, ‖f v * Z‖ ≤ c * v ^ k / k.factorial) :
    ‖YMFlow.Lib.Misc.conv_F2_6 X Z f m‖ ≤ c * m ^ (k + 1) / (k + 1).factorial := by
  have hk : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have key : ‖YMFlow.Lib.Misc.conv_F2_6 X Z f m‖ ≤ ∫ u in (0 : ℝ)..m, c / k.factorial * (m - u) ^ k := by
    refine intervalIntegral.norm_integral_le_of_norm_le hm ?_ ?_
    · refine Filter.Eventually.of_forall fun u hu => ?_
      have h1 : ‖f (m - u) * Z‖ ≤ c * (m - u) ^ k / k.factorial :=
        hfb _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
      calc ‖f (m - u) * Z * exp (u • X)‖ ≤ ‖f (m - u) * Z‖ := hU _ _
        _ ≤ _ := h1
        _ = c / k.factorial * (m - u) ^ k := by ring
    · exact (continuous_const.mul (by fun_prop)).intervalIntegrable _ _
  refine key.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_sub_pow]
  have : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [this]
  field_simp

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
theorem norm_Tn_succ_le (X : 𝔸) (hU : ∀ (u : ℝ) (A : 𝔸), ‖A * exp (u • X)‖ ≤ ‖A‖)
    (hL : ∀ (u : ℝ) (A : 𝔸), ‖exp (u • X) * A‖ ≤ ‖A‖) :
    ∀ (n : ℕ) (Y : Fin (n + 1) → 𝔸) {m : ℝ}, 0 ≤ m →
      ‖Tn X (n + 1) Y m‖ ≤ (∏ i, ‖Y i‖) * m ^ (n + 1) / (n + 1).factorial
  | 0, Y, m, hm => by
    have h := norm_conv_le_of_right X (Y (Fin.last 0)) hU (f := fun v => exp (v • X))
      (c := ‖Y (Fin.last 0)‖) 0 hm (fun v _ => by simpa using hL v (Y (Fin.last 0)))
    simpa [Tn] using h
  | n + 1, Y, m, hm => by
    have h := norm_conv_le_of_right X (Y (Fin.last (n + 1))) hU
      (f := Tn X (n + 1) (Fin.init Y))
      (c := (∏ i : Fin (n + 1), ‖Y i.castSucc‖) * ‖Y (Fin.last (n + 1))‖) (n + 1) hm
      (fun v hv => by
        have h1 := norm_Tn_succ_le X hU hL n (Fin.init Y) hv.1
        calc ‖Tn X (n + 1) (Fin.init Y) v * Y (Fin.last (n + 1))‖
            ≤ ‖Tn X (n + 1) (Fin.init Y) v‖ * ‖Y (Fin.last (n + 1))‖ := norm_mul_le _ _
          _ ≤ (∏ i, ‖Fin.init Y i‖) * v ^ (n + 1) / (n + 1).factorial * ‖Y (Fin.last (n + 1))‖ := by
            gcongr
          _ = _ := by simp only [Fin.init]; ring)
    refine h.trans (le_of_eq ?_)
    rw [Fin.prod_univ_castSucc (fun i => ‖Y i‖)]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace MeasureTheory Function Set
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem exp_smul_star_mul (X : Matrix (Fin N) (Fin N) ℂ) (hX : star X = -X) (u : ℝ) :
    star (exp (u • X)) * exp (u • X) = 1 ∧ exp (u • X) * star (exp (u • X)) = 1 := by
  have h : exp (u • X) ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := by
    refine exp_mem_unitary_of_mem_skewAdjoint ?_
    rw [skewAdjoint.mem_iff, star_smul, hX, smul_neg, star_trivial]
  exact ⟨Unitary.star_mul_self_of_mem h, Unitary.mul_star_self_of_mem h⟩

theorem norm_Tn_unitary_le {X : Matrix (Fin N) (Fin N) ℂ} (hX : star X = -X) (n : ℕ)
    (Y : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) {m : ℝ} (hm : 0 ≤ m) :
    ‖Tn X (n + 1) Y m‖ ≤ (∏ i, ‖Y i‖) * m ^ (n + 1) / (n + 1).factorial :=
  norm_Tn_succ_le X
    (fun u A => ((frob_mul_unitary_right (exp_smul_star_mul X hX u).2 A)).le)
    (fun u A => ((frob_mul_unitary_left (exp_smul_star_mul X hX u).1 A)).le) n Y hm

/-- For skew-Hermitian `X` the `j`-th derivative of `exp` has norm at most one (Frobenius norm). -/
theorem norm_iteratedFDeriv_exp_le {X : Matrix (Fin N) (Fin N) ℂ} (hX : star X = -X) {j : ℕ}
    (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (fun Z : Matrix (Fin N) (Fin N) ℂ => exp Z) X‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun Y => ?_
  have e : iteratedFDeriv ℝ (n + 1) (fun Z : Matrix (Fin N) (Fin N) ℂ => exp Z) X Y =
      ∑ σ : Equiv.Perm (Fin (n + 1)), Tn X (n + 1) (fun i => Y (σ i)) 1 :=
    iteratedFDeriv_exp_eq X (n + 1) Y
  rw [e]
  have hb : ∀ σ : Equiv.Perm (Fin (n + 1)),
      ‖Tn X (n + 1) (fun i => Y (σ i)) 1‖ ≤ (∏ i, ‖Y i‖) / (n + 1).factorial := by
    intro σ
    have := norm_Tn_unitary_le hX n (fun i => Y (σ i)) (m := 1) zero_le_one
    simp only [one_pow, mul_one] at this
    rwa [Equiv.prod_comp σ (fun i => ‖Y i‖)] at this
  calc ‖∑ σ : Equiv.Perm (Fin (n + 1)), Tn X (n + 1) (fun i => Y (σ i)) 1‖
      ≤ ∑ σ : Equiv.Perm (Fin (n + 1)), ‖Tn X (n + 1) (fun i => Y (σ i)) 1‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin (n + 1)), (∏ i, ‖Y i‖) / (n + 1).factorial :=
        Finset.sum_le_sum fun σ _ => hb σ
    _ = 1 * ∏ i, ‖Y i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        have : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace MeasureTheory Function Set

/-- The simplex `{t ≥ 0, Σ t ≤ m}`. -/
def simplexSet (n : ℕ) (m : ℝ) : Set (Fin n → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ m}

theorem isClosed_simplexSet (n : ℕ) (m : ℝ) : IsClosed (simplexSet n m) := by
  have h1 : IsClosed {t : Fin n → ℝ | ∀ i, 0 ≤ t i} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {t : Fin n → ℝ | ∑ i, t i ≤ m} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

theorem isCompact_simplexSet (n : ℕ) (m : ℝ) : IsCompact (simplexSet n m) := by
  refine (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := m))).of_isClosed_subset
    (isClosed_simplexSet n m) ?_
  intro t ht i _
  refine ⟨ht.1 i, ?_⟩
  exact (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)).trans ht.2

theorem measurableSet_simplexSet (n : ℕ) (m : ℝ) : MeasurableSet (simplexSet n m) :=
  (isClosed_simplexSet n m).measurableSet

theorem simplexSet_eq_univ_of_zero (m : ℝ) (hm : 0 ≤ m) : simplexSet 0 m = univ := by
  ext t
  simp [simplexSet, hm]

theorem snoc_mem_simplexSet_iff {n : ℕ} (t : Fin n → ℝ) (u m : ℝ) :
    (Fin.snoc (α := fun _ => ℝ) t u : Fin (n + 1) → ℝ) ∈ simplexSet (n + 1) m ↔
      0 ≤ u ∧ t ∈ simplexSet n (m - u) := by
  simp only [simplexSet, mem_setOf_eq, Fin.forall_fin_succ', Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, h1, by linarith⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨⟨h1, h2⟩, by linarith⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace MeasureTheory Function Set
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- The integrand of the Dyson integral over the simplex. -/
def simpInt (X : 𝔸) (n : ℕ) (Y : Fin n → 𝔸) (m : ℝ) (t : Fin n → ℝ) : 𝔸 :=
  exp ((m - ∑ i, t i) • X) * (List.ofFn fun i => Y i * exp (t i • X)).prod

theorem continuous_listProd_ofFn (X : 𝔸) : ∀ (n : ℕ) (Y : Fin n → 𝔸),
    Continuous fun t : Fin n → ℝ => (List.ofFn fun i => Y i * exp (t i • X)).prod
  | 0, _ => by simpa using continuous_const
  | n + 1, Y => by
    have ih := (continuous_listProd_ofFn X n (fun i => Y i.castSucc)).comp
      (continuous_pi fun i : Fin n => continuous_apply (Fin.castSucc i) :
        Continuous fun t : Fin (n + 1) → ℝ => fun i : Fin n => t i.castSucc)
    simp only [List.ofFn_succ', List.prod_concat]
    exact ih.mul (continuous_const.mul
      ((continuous_exp_smul X).comp (continuous_apply (Fin.last n))))

theorem continuous_simpInt (X : 𝔸) (n : ℕ) (Y : Fin n → 𝔸) (m : ℝ) :
    Continuous (simpInt X n Y m) := by
  have := continuous_listProd_ofFn X n Y
  have := continuous_exp_smul X
  unfold simpInt
  fun_prop

omit [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
theorem integrableOn_simplexSet {n : ℕ} {m : ℝ} {g : (Fin n → ℝ) → 𝔸} (hg : Continuous g) :
    IntegrableOn g (simplexSet n m) :=
  hg.continuousOn.integrableOn_compact (isCompact_simplexSet n m)

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
theorem simpInt_snoc (X : 𝔸) (n : ℕ) (Y : Fin (n + 1) → 𝔸) (m u : ℝ) (t : Fin n → ℝ) :
    simpInt X (n + 1) Y m (Fin.snoc t u) =
      simpInt X n (Fin.init Y) (m - u) t * Y (Fin.last n) * exp (u • X) := by
  unfold simpInt
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_succ',
    List.prod_concat, Fin.init]
  have : m - (∑ i, t i + u) = m - u - ∑ i, t i := by ring
  rw [this]
  simp only [mul_assoc]

omit [NormedAlgebra ℚ 𝔸] in
theorem integral_mul_const_alg {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → 𝔸}
    (hf : Integrable f μ) (c : 𝔸) : ∫ a, f a * c ∂μ = (∫ a, f a ∂μ) * c := by
  have := ContinuousLinearMap.integral_comp_comm ((ContinuousLinearMap.mul ℝ 𝔸).flip c) hf
  simpa using this

theorem inner_integral (X : 𝔸) (n : ℕ) (Y : Fin (n + 1) → 𝔸) {m : ℝ}
    (ih : ∀ (Y : Fin n → 𝔸) {m : ℝ}, 0 ≤ m →
      Tn X n Y m = ∫ t in simplexSet n m, simpInt X n Y m t) (u : ℝ) :
    ∫ t : Fin n → ℝ, (simplexSet (n + 1) m).indicator (simpInt X (n + 1) Y m) (Fin.snoc t u) =
      (Icc 0 m).indicator
        (fun u => Tn X n (Fin.init Y) (m - u) * Y (Fin.last n) * exp (u • X)) u := by
  by_cases hu : u ∈ Icc 0 m
  · rw [indicator_of_mem hu]
    have hS : ∀ t : Fin n → ℝ, (simplexSet (n + 1) m).indicator (simpInt X (n + 1) Y m)
        (Fin.snoc t u) = (simplexSet n (m - u)).indicator
          (fun t => simpInt X n (Fin.init Y) (m - u) t * Y (Fin.last n) * exp (u • X)) t := by
      intro t
      by_cases ht : t ∈ simplexSet n (m - u)
      · rw [indicator_of_mem ((snoc_mem_simplexSet_iff t u m).2 ⟨hu.1, ht⟩), indicator_of_mem ht,
          simpInt_snoc]
      · rw [indicator_of_notMem (fun h => ht ((snoc_mem_simplexSet_iff t u m).1 h).2),
          indicator_of_notMem ht]
    simp_rw [hS]
    rw [integral_indicator (measurableSet_simplexSet _ _),
      integral_mul_const_alg, integral_mul_const_alg, ← ih _ (by linarith [hu.2])]
    · exact integrableOn_simplexSet (continuous_simpInt X n _ _)
    · exact integrableOn_simplexSet (((continuous_simpInt X n _ _).mul continuous_const))
  · rw [indicator_of_notMem hu]
    have : ∀ t : Fin n → ℝ, (simplexSet (n + 1) m).indicator (simpInt X (n + 1) Y m)
        (Fin.snoc t u) = 0 := by
      intro t
      refine indicator_of_notMem (fun h => hu ?_) _
      obtain ⟨h0, h1⟩ := (snoc_mem_simplexSet_iff t u m).1 h
      refine ⟨h0, ?_⟩
      have := h1.2
      have : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => h1.1 i
      linarith
    simp [this]

theorem Tn_eq_integral (X : 𝔸) : ∀ (n : ℕ) (Y : Fin n → 𝔸) {m : ℝ}, 0 ≤ m →
    Tn X n Y m = ∫ t in simplexSet n m, simpInt X n Y m t
  | 0, Y, m, hm => by
    rw [simplexSet_eq_univ_of_zero m hm, setIntegral_univ, integral_unique]
    have hv : (volume : Measure (Fin 0 → ℝ)).real univ = 1 := by
      rw [measureReal_def, volume_pi, Measure.pi_of_empty]; simp
    simp [simpInt, Tn, hv]
  | n + 1, Y, m, hm => by
    have ih := Tn_eq_integral X n
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n) with he
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    set S := simplexSet (n + 1) m with hS
    set F := simpInt X (n + 1) Y m with hF
    have hesymm : ∀ (u : ℝ) (t : Fin n → ℝ), e.symm (u, t) = Fin.snoc t u := by
      intro u t
      simp [he, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_last']
    rw [← integral_indicator (measurableSet_simplexSet _ _)]
    have h1 : ∫ t, S.indicator F t =
        ∫ p : ℝ × (Fin n → ℝ), S.indicator F (e.symm p) ∂(volume.prod volume) := by
      rw [← hmp.integral_comp' (fun p => S.indicator F (e.symm p))]
      simp
    have hint : Integrable (fun p : ℝ × (Fin n → ℝ) => S.indicator F (e.symm p))
        (volume.prod volume) := by
      have := (hmp.symm).integrable_comp_emb e.symm.measurableEmbedding
        (g := S.indicator F)
      refine this.2 ?_
      rw [integrable_indicator_iff (measurableSet_simplexSet _ _)]
      exact integrableOn_simplexSet (continuous_simpInt X _ _ _)
    rw [h1, integral_prod _ hint]
    have h2 : ∀ x : ℝ, ∫ y : Fin n → ℝ, S.indicator F (e.symm (x, y)) =
        (Icc 0 m).indicator
          (fun u => Tn X n (Fin.init Y) (m - u) * Y (Fin.last n) * exp (u • X)) x := by
      intro x
      simp only [hesymm]
      exact inner_integral X n Y ih x
    simp only [h2]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hm]
    rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder

theorem projOf_idem (h : Dir → ℂ) : projOf h * projOf h = projOf h := by
  by_cases hh : h = 0
  · simp [projOf, hh]
  rw [mul_projOf, projOf_mulVec_self hh]
  rfl

theorem piOf_idem (h : Dir → ℂ) : piOf h * piOf h = piOf h := by
  unfold piOf
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, projOf_idem]
  simp

theorem projOf_herm (h : Dir → ℂ) : (projOf h)ᴴ = projOf h := by
  unfold projOf
  rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  congr 1
  rw [star_inv₀]
  congr 1
  rw [← star_dotProduct_star, star_star, dotProduct_comm]

theorem piOf_herm (h : Dir → ℂ) : (piOf h)ᴴ = piOf h := by
  rw [piOf, conjTranspose_sub, conjTranspose_one, projOf_herm]

/-- Uniqueness of the transverse inverse, the invertibility of `Y + P` being a consequence. -/
theorem transInv_of {Y X : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hh : h ≠ 0) (hY : Y *ᵥ h = 0)
    (hY' : star h ᵥ* Y = 0) (hX : X *ᵥ h = 0) (hXY : X * Y = piOf h) : X = transInvMat Y h := by
  have hXP : X * projOf h = 0 := by rw [mul_projOf, hX]; simp
  have h1 : (X + projOf h) * (Y + projOf h) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hXY, hXP, projOf_mul_eq_zero hY',
      projOf_idem, piOf]
    abel
  have hu : IsUnit (Y + projOf h).det := by
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at this
    exact IsUnit.of_mul_eq_one _ this
  exact transInvMat_unique hh hY hY' hu hX hXY

theorem hvec_ne_zero {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) : hvec k ≠ 0 := by
  intro h
  apply hk0
  funext i
  have h1 : Complex.exp (Complex.I * (k i : ℂ)) = 1 := by
    have := congrFun h i
    simp only [hvec, Pi.zero_apply, sub_eq_zero] at this
    exact this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have h2 : (k i : ℂ) = n * (2 * Real.pi) := by
    have := hn
    rw [show (n : ℂ) * (2 * Real.pi * Complex.I) = Complex.I * (n * (2 * Real.pi)) by ring] at this
    exact mul_left_cancel₀ Complex.I_ne_zero this
  have h3 : k i = n * (2 * Real.pi) := by exact_mod_cast h2
  have hb := (Set.mem_Icc.1 hk)
  have hlo : -Real.pi ≤ k i := hb.1 i
  have hhi : k i ≤ Real.pi := hb.2 i
  have hpi := Real.pi_pos
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      nlinarith
  rw [h3, hn0]
  simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
variable {N l : ℕ}

theorem abs_inner_basis_le (a : LieIdx N) (v : Lie N) : |inner ℝ (lieBasis N a) v| ≤ ‖v‖ := by
  have := abs_real_inner_le_norm (lieBasis N a) v
  simpa using this

/-- The size of the basis, plus one. -/
noncomputable def nn (N : ℕ) : ℝ := (Fintype.card (LieIdx N) : ℝ) + 1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- `L₇ = (log α)^{2D+7}`. -/
def L7 (_S : EventSetting F m hm1 c₁ χ₀ D) : ℝ := Real.log (F.βs m) ^ (2 * D + 7)

open Classical in
/-- `Â(U')`: the field `A` as a function of the gauge transformed field. -/
def Ahat (S : EventSetting F m hm1 c₁ χ₀ D) (U : Field (Torus (F.side m)) (SU N)) :
    Field (Torus (F.side m)) (Lie N) := fun e =>
  if LinkOfCellsT (F.side_succ hm1) S.o S.RY e then
    (if absSU (U e) < c₁ then S.s⁻¹ • logSU (U e) else S.s⁻¹ • S.Xstar)
  else 0

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

open Classical in
/-- `χ̂(U')`: the cut-off as a function of the gauge transformed field. -/
def chiHat_Hessian (S : EventSetting F m hm1 c₁ χ₀ D) (U : Field (Torus (F.side m)) (SU N)) : ℝ :=
  ∏ e ∈ Finset.univ.filter (LinkOfCellsT (F.side_succ hm1) S.o S.RY),
    χ₀ (‖Ahat S U e‖ / L7 S)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ} {L : ℕ+}

theorem continuous_gaugeAct (g : Gauge (Torus L) N) :
    Continuous (gaugeAct g : Field (Torus L) (SU N) → Field (Torus L) (SU N)) := by
  unfold gaugeAct
  fun_prop

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

instance  instSubsingletonChainIdxOfNatNat : Subsingleton (F.ChainIdx 0) :=
  ⟨by rintro (_ | ⟨i, _⟩) (_ | ⟨i', _⟩) <;> first | rfl | exact i.elim0 | exact i'.elim0⟩

theorem indep_zero (μ₀ : Measure (Field (Torus (F.side 0)) (SU N))) [IsProbabilityMeasure μ₀] :
    _root_.YMFlow.Joint.Indep F 0 μ₀ μ₀ :=
  haveI : IsProbabilityMeasure (show Measure (F.chainSpace 0) from μ₀) := ‹_›
  ⟨iIndepFun.of_subsingleton, Measure.map_id, fun i => i.elim0, fun i => i.elim0⟩

instance isProbabilityMeasure_chainFrom : ∀ (j : ℕ) (U : Field (Torus (F.side 0)) (SU N)),
    IsProbabilityMeasure (F.chainFrom j U)
  | 0, U => by
      change IsProbabilityMeasure (Measure.dirac U)
      infer_instance
  | j + 1, U => by
      haveI := isProbabilityMeasure_chainFrom j U
      change IsProbabilityMeasure ((F.chainFrom j U).prod (lawR F j))
      infer_instance

theorem indep_chainFrom : ∀ (j : ℕ) (U : Field (Torus (F.side 0)) (SU N)),
    _root_.YMFlow.Joint.Indep F j (F.chainFrom j U) (Measure.dirac U)
  | 0, U => indep_zero F (Measure.dirac U)
  | j + 1, U => by
      haveI := isProbabilityMeasure_chainFrom F j U
      exact indep_step F j (indep_chainFrom j U)

theorem indep_chainLaw : ∀ (j : ℕ) (h : F.Def j),
    _root_.YMFlow.Joint.Indep F j (F.chainLaw j h) (wilsonLaw (F.side 0) (F.βs 0))
  | 0, _ => by
      haveI := isProbabilityMeasure_wilsonLaw N (F.side 0) (F.βs 0)
      exact indep_zero F (wilsonLaw (F.side 0) (F.βs 0))
  | j + 1, h => by
      haveI := F.isProbabilityMeasure_chainLaw j h.prev
      exact indep_step F j (indep_chainLaw j h.prev)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow MeasureTheory Matrix
open scoped ENNReal NNReal ComplexOrder MatrixOrder

theorem ae_ne_zero_kbox : ∀ᵐ k : Dir → ℝ ∂(volume.restrict kbox), k ≠ 0 :=
  ae_restrict_of_ae ((Set.countable_singleton (0 : Dir → ℝ)).ae_notMem volume)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
open YMFlow

theorem pi_mulVec_perp {h x : Dir → ℂ} (hx : star h ⬝ᵥ x = 0) : piOf h *ᵥ x = x := by
  rw [piOf, sub_mulVec, projOf_mulVec, hx]
  simp

theorem re_swap (a b : Dir → ℂ) : (star a ⬝ᵥ b).re = (star b ⬝ᵥ a).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem hsq_dot (k : Dir → ℝ) : star (hvec k) ⬝ᵥ hvec k = (hsq k : ℂ) := by
  simp only [dotProduct, Pi.star_apply, hsq, Complex.ofReal_sum, Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_conj_mul_self).symm

theorem hsq_pos_of_ne {k : Dir → ℝ} (h : hvec k ≠ 0) : 0 < hsq k := by
  have h1 : 0 ≤ hsq k := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  refine lt_of_le_of_ne h1 fun h0 => h ?_
  have : star (hvec k) ⬝ᵥ hvec k = 0 := by rw [hsq_dot, ← h0]; simp
  exact dotProduct_star_self_eq_zero.1 this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {L : ℕ+} {h : ℕ}

theorem hol_eq (U : Field (Torus L) (SU N)) (p : Plaq (Torus L)) :
    YMFlow.hol U p = U (p.links 0) * U (p.links 1) * (U (p.links 2))⁻¹ * (U (p.links 3))⁻¹ := rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
variable {N : ℕ}

/-- `x ↦ (K x)_e` is measurable. -/
theorem measurable_act (K : Kern) (e : Link ℤ) :
    Measurable fun x : Field ℤ (Lie N) => K.act x e :=
  Measurable.tsum fun f => ((measurable_pi_apply f)).const_smul (K e f)

/-- `K.act` is measurable. -/
theorem measurable_act' (K : Kern) : Measurable fun x : Field ℤ (Lie N) => K.act x :=
  measurable_pi_lambda _ fun e => measurable_act K e

/-- `x ↦ P(x)` is measurable. -/
theorem measurable_eval {d : ℕ} (P : Poly N d) : Measurable fun x : Field ℤ (Lie N) => P.eval x := by
  unfold Poly.eval
  refine Finset.measurable_sum _ fun l _ => Measurable.tsum fun es => ?_
  exact (P.coef l es).cont.measurable.comp
    (measurable_pi_lambda _ fun s => measurable_pi_apply (es s))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

/-- The link `e + v`. -/
def tl (v : Pt ℤ) (e : Link ℤ) : Link ℤ := (e.1 + v, e.2)

theorem tl_injective (v : Pt ℤ) : Function.Injective (tl v) := by
  intro a b h
  simp only [tl, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

theorem mem_shiftLinks (v : Pt ℤ) (X : Finset (Link ℤ)) (e : Link ℤ) :
    tl v e ∈ shiftLinks v X ↔ e ∈ X := by
  unfold shiftLinks
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, h⟩
    have : f = e := tl_injective v h
    rwa [← this]
  · intro h
    exact ⟨e, h, rfl⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem quad_eq_sum_superset (K : Kern) (B : Link ℤ →₀ ℝ) (s : Finset (Link ℤ))
    (hs : B.support ⊆ s) : Kern.quad K B = ∑ f ∈ s, ∑ f' ∈ s, B f * K f f' * B f' := by
  unfold Kern.quad
  rw [Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_subset hs]
    intro f' _ hf'
    rw [Finsupp.notMem_support_iff.1 hf']
    simp
  · intro f _ hf
    rw [Finsupp.notMem_support_iff.1 hf]
    simp

theorem norm_ap_le (σ : PointSym) (k : Dir → ℝ) : ‖YMFlow.Lib.LatticeSym.ap σ k‖ ≤ ‖k‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  rw [YMFlow.Lib.LatticeSym.ap_def]
  have := norm_le_pi_norm k (σ.1.symm a)
  split_ifs <;> simpa using this

theorem norm_ap (σ : PointSym) (k : Dir → ℝ) : ‖YMFlow.Lib.LatticeSym.ap σ k‖ = ‖k‖ := by
  refine le_antisymm (norm_ap_le σ k) ?_
  have := norm_ap_le (inversePointSym σ) (YMFlow.Lib.LatticeSym.ap σ k)
  rwa [YMFlow.Lib.LatticeSym.ap_ap_inv] at this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
variable {N : ℕ}

theorem exp_arg_mul_I (θ : ℝ) :
    Complex.exp ((Complex.arg (Complex.exp (θ * Complex.I)) : ℝ) * Complex.I) =
      Complex.exp (θ * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp (θ * Complex.I))
  rw [Complex.norm_exp_ofReal_mul_I] at h
  simpa using h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {R S : Type} [DecidableEq R] [DecidableEq S]

omit [DecidableEq S] in
theorem dependsOn_transport (φ : Link S → Link R) {f : Field S (SU N) → ℝ} {X : Finset (Link S)}
    (hf : DependsOn f (X : Set (Link S))) :
    DependsOn (fun W : Field R (SU N) => f (W ∘ φ)) ((X.image φ : Finset (Link R)) : Set (Link R)) := by
  intro V V' h
  apply hf
  intro e he
  have hm : φ e ∈ X.image φ := Finset.mem_image_of_mem _ (Finset.mem_coe.mp he)
  exact h _ (Finset.mem_coe.mpr hm)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem mem_kbox_iff (u : Dir → ℝ) : u ∈ kbox ↔ ∀ a, -Real.pi ≤ u a ∧ u a ≤ Real.pi := by
  simp [kbox, Set.mem_Icc, Pi.le_def, forall_and]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal

theorem convex_strip (w : ℝ) : Convex ℝ (stripS w) := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb hab α => ?_
  have e : ((a • x + b • y) α).im = a * (x α).im + b * (y α).im := by
    simp [Complex.add_im, Complex.real_smul]
  rw [e]
  have h1 := hx α
  have h2 := hy α
  calc |a * (x α).im + b * (y α).im| ≤ a * |(x α).im| + b * |(y α).im| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    _ < a * w + b * w := by
        have := mul_lt_mul_of_pos_left h1 ha
        have := mul_lt_mul_of_pos_left h2 hb
        linarith
    _ = w := by rw [← add_mul, hab, one_mul]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius
variable {N : ℕ}

theorem isProbabilityMeasure_omegaLaw (Lc : ℕ+) : IsProbabilityMeasure (omegaLaw Lc) := by
  unfold omegaLaw
  infer_instance

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow MeasureTheory
variable {N : ℕ} {ε : ℝ}

theorem Q_gauge_pointwise (K : Construction N ε) {Lc Lf : ℕ+} (h : (Lf : ℕ) = K.b * Lc)
    (g : Gauge (Torus Lf) N) (U : Field (Torus Lf) (SU N)) (e : Link (Torus Lc))
    (h1 : ∀ ω ω' : Ω Lc, K.Q h U ω e = K.Q h U ω' e)
    (h2 : ∀ ω ω' : Ω Lc, K.Q h (gaugeAct g U) ω e = K.Q h (gaugeAct g U) ω' e) (ω : Ω Lc) :
    K.Q h (gaugeAct g U) ω e =
      g (coarsePt h e.1) * K.Q h U ω e * (g (coarsePt h e.tgt))⁻¹ := by
  have hlaw := K.Q_gauge h g U
  set F : Ω Lc → Field (Torus Lc) (SU N) := fun ω => K.Q h (gaugeAct g U) ω with hF
  set G : Ω Lc → Field (Torus Lc) (SU N) := fun ω => gaugeAct (fun y => g (coarsePt h y)) (K.Q h U ω)
    with hG
  have hFm : Measurable F := (K.Q_meas h).comp (measurable_const.prodMk measurable_id)
  set S : Set (Field (Torus Lc) (SU N)) := {φ | φ e = K.Q h (gaugeAct g U) ω e} with hS
  have hSm : MeasurableSet S :=
    measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  have hFS : (omegaLaw Lc).map F S = 1 := by
    rw [Measure.map_apply hFm hSm]
    have : F ⁻¹' S = Set.univ := by
      ext ω'; simp [hS, hF, h2 ω ω']
    rw [this]; exact measure_univ
  have hne : NeZero ((omegaLaw Lc).map G) := by
    refine ⟨fun h0 => ?_⟩
    rw [hlaw, h0] at hFS
    simp at hFS
  have hGm : AEMeasurable G (omegaLaw Lc) := aemeasurable_of_map_neZero hne
  have hGS : (omegaLaw Lc).map G S = 1 := by rw [← hlaw]; exact hFS
  rw [Measure.map_apply_of_aemeasurable hGm hSm] at hGS
  have hpos : (omegaLaw Lc) (G ⁻¹' S) ≠ 0 := by rw [hGS]; exact one_ne_zero
  obtain ⟨ω1, hω1⟩ := nonempty_of_measure_ne_zero hpos
  have hω1' : G ω1 e = K.Q h (gaugeAct g U) ω e := hω1
  have hGe : ∀ ω', G ω' e = g (coarsePt h e.1) * K.Q h U ω' e * (g (coarsePt h e.tgt))⁻¹ := fun ω' => rfl
  rw [← hω1', hGe ω1, h1 ω1 ω]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem three_le_beta (hm : F.Def m) : 3 ≤ F.βs m := (F.adm m hm).three_le

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ} {L : ℕ+}

theorem boundedBorel_prod {Ω : Type} [MeasurableSpace Ω] {ι : Type} (s : Finset ι)
    (f : ι → Ω → ℝ) (hm : ∀ x, Measurable (f x)) {M : ℝ} (hb : ∀ x ω, |f x ω| ≤ M) :
    IsBoundedBorel (fun ω => ∏ x ∈ s, f x ω) := by
  refine ⟨Finset.measurable_prod _ fun x _ => hm x, M ^ s.card, fun ω => ?_⟩
  rw [Finset.abs_prod]
  calc ∏ x ∈ s, |f x ω| ≤ ∏ _x ∈ s, M :=
        Finset.prod_le_prod (fun x _ => abs_nonneg _) fun x _ => hb x ω
    _ = M ^ s.card := by simp

theorem isBoundedBorel_lin {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : IsBoundedBorel f)
    (hg : IsBoundedBorel g) (c : ℝ) : IsBoundedBorel (fun ω => f ω + c * g ω) := by
  obtain ⟨hfm, Mf, hMf⟩ := hf
  obtain ⟨hgm, Mg, hMg⟩ := hg
  refine ⟨hfm.add (hgm.const_mul c), Mf + |c| * Mg, fun ω => ?_⟩
  calc |f ω + c * g ω| ≤ |f ω| + |c * g ω| := abs_add_le _ _
    _ ≤ Mf + |c| * Mg := by
        rw [abs_mul]
        exact add_le_add (hMf ω) (mul_le_mul_of_nonneg_left (hMg ω) (abs_nonneg c))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The reference measure `Haar ⊗ ω` of `P̃_V`. -/
abbrev nu (F : Flow K) (m : ℕ) : Measure (F.Fine m × Ω (F.side (m + 1))) :=
  (haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))

theorem measurable_cdV (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    Measurable (F.condDensity m hm1 V) :=
  (measurable_cd F m hm1).comp (measurable_id.prodMk measurable_const)

end YMFlow.Lib.Misc
