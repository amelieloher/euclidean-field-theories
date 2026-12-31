module

public import SigmaModel.Proofs.Step.WindowRetained.MatrixJets

/-! Quadratic energy readouts have polynomial ordinary jets on a finite region.
The coefficients are fixed, and the path changes just the three vector fields.
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {E J F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]

/-- A finite row with absolute entry bound K costs its cardinality. -/
theorem weighted_path_sum (a : E) (f : J → E → F) (c : J → ℝ) (K R : ℝ)
    (_hK : 0 ≤ K) (hR : 0 ≤ R) (hc : ∀ j, |c j| ≤ K)
    (hf : ∀ j, LiftFlatScore.JetAt 8 (f j) a R) :
    LiftFlatScore.JetAt 8 (fun t => ∑ j, c j • f j t) a
      (Fintype.card J * K * R) := by
  have H := LiftFlatScore.JetAt.sum Finset.univ (fun j _ => (hf j).smul (c j))
  apply H.mono
  calc
    _ ≤ ∑ _ : J, K * R := Finset.sum_le_sum fun j _ => by
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc j) hR
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

variable {I J' O H : Type} [Fintype I] [Fintype J'] [Fintype O] [Fintype H]
  {n : ℕ} (D : E → EnergyData I J' O H n) (a : E) (K R : ℝ)

/-- The only data needed for quadratic row jets. The vector inputs may vary
arbitrarily in the path parameter. -/
structure QuadraticEnergyPath : Prop where
  kernel : ∀ t, (D t).c₀ = (D a).c₀ ∧ (D t).root = (D a).root ∧
    (D t).root' = (D a).root' ∧ (D t).isoM = (D a).isoM ∧ (D t).isoN = (D a).isoN
  branch : ∀ t, (D t).clip = false ∧ (D t).mask' = 1
  kinetic : |Real.sqrt (D a).c₀| ≤ K
  root : ∀ i j, |(D a).root i j| ≤ K
  root' : ∀ i j, |(D a).root' i j| ≤ K
  isoM : ∀ i j, |(D a).isoM i j| ≤ K
  isoN : ∀ i j, |(D a).isoN i j| ≤ K
  grad : ∀ i, LiftFlatScore.JetAt 8 (fun t => (D t).grad i) a R
  grad' : ∀ i, LiftFlatScore.JetAt 8 (fun t => (D t).grad' i) a R
  obs : ∀ i, LiftFlatScore.JetAt 8 (fun t => (D t).obs i) a R

omit [Fintype J'] [Fintype O] [Fintype H] in
/-- The fine rows use one fixed coefficient or a finite root row. -/
theorem QuadraticEnergyPath.fine_jet {D : E → EnergyData I J' O H n} {a : E} {K R : ℝ}
    (h : QuadraticEnergyPath D a K R) (hK : 0 ≤ K) (hR : 0 ≤ R) (i : Fin 2 × I) :
    LiftFlatScore.JetAt 8 (fun t => (D t).X i) a ((1 + Fintype.card I) * K * R) := by
  by_cases hi : i.1 = 0
  · have he : (fun t => (D t).X i) = fun t => Real.sqrt (D a).c₀ • (D t).grad i.2 := by
      funext t
      simp [EnergyData.X, hi, (h.kernel t).1]
    rw [he]
    apply ((h.grad i.2).smul _).mono
    rw [Real.norm_eq_abs]
    calc
      _ ≤ K * R := mul_le_mul_of_nonneg_right h.kinetic hR
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · have he : (fun t => (D t).X i) = fun t => ∑ j, (D a).root i.2 j • (D t).grad j := by
      funext t
      simp [EnergyData.X, hi, (h.kernel t).2.1]
    rw [he]
    apply (weighted_path_sum a _ _ K R hK hR (h.root i.2) h.grad).mono
    gcongr
    linarith

omit [Fintype I] [Fintype O] [Fintype H] in
/-- The coarse rows obey the same estimate and agree with ζ on the quadratic branch. -/
theorem QuadraticEnergyPath.coarse_jet {D : E → EnergyData I J' O H n} {a : E} {K R : ℝ}
    (h : QuadraticEnergyPath D a K R) (hK : 0 ≤ K) (hR : 0 ≤ R) (i : Fin 2 × J') :
    LiftFlatScore.JetAt 8 (fun t => (D t).X' i) a ((1 + Fintype.card J') * K * R) := by
  by_cases hi : i.1 = 0
  · have he : (fun t => (D t).X' i) = fun t => Real.sqrt (D a).c₀ • (D t).grad' i.2 := by
      funext t
      simp [EnergyData.X', hi, (h.kernel t).1]
    rw [he]
    apply ((h.grad' i.2).smul _).mono
    rw [Real.norm_eq_abs]
    calc
      _ ≤ K * R := mul_le_mul_of_nonneg_right h.kinetic hR
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · have he : (fun t => (D t).X' i) = fun t => ∑ j, (D a).root' i.2 j • (D t).grad' j := by
      funext t
      simp [EnergyData.X', hi, (h.kernel t).2.2.1]
    rw [he]
    apply (weighted_path_sum a _ _ K R hK hR (h.root' i.2) h.grad').mono
    gcongr
    linarith

omit [Fintype I] [Fintype O] [Fintype H] in
theorem QuadraticEnergyPath.zeta_eq {D : E → EnergyData I J' O H n} {a : E} {K R : ℝ} (h :
    QuadraticEnergyPath D a K R)
    (t : E) (i : Fin 2 × J') : (D t).ζ i = (D t).X' i := by
  unfold EnergyData.ζ EnergyData.X' EnergyData.Long
  rw [(h.branch t).1, (h.branch t).2]
  simp
  simp_all

omit [Fintype I] [Fintype O] [Fintype H] in
theorem QuadraticEnergyPath.zw_jet {D : E → EnergyData I J' O H n} {a : E} {K R : ℝ} (h :
    QuadraticEnergyPath D a K R)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (i : (Fin 2 × I) ⊕ O) :
    LiftFlatScore.JetAt 8 (fun t => (D t).zw i) a
      (Fintype.card (Fin 2 × J') * K * ((1 + Fintype.card J') * K * R)) := by
  have he : (fun t => (D t).zw i) = fun t => ∑ j, (D a).isoM i j • (D t).X' j := by
    funext t
    simp [EnergyData.zw, (h.kernel t).2.2.2.1, h.zeta_eq]
  rw [he]
  exact weighted_path_sum a _ _ K _ hK (by positivity) (h.isoM i)
    (fun j => h.coarse_jet hK hR j)

omit [Fintype I] [Fintype O] [Fintype H] in
theorem QuadraticEnergyPath.normal_jet {D : E → EnergyData I J' O H n} {a : E} {K R : ℝ} (h :
    QuadraticEnergyPath D a K R)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (i : H) :
    LiftFlatScore.JetAt 8 (fun t => (D t).Nζ i) a
      (Fintype.card (Fin 2 × J') * K * ((1 + Fintype.card J') * K * R)) := by
  have he : (fun t => (D t).Nζ i) = fun t => ∑ j, (D a).isoN i j • (D t).X' j := by
    funext t
    simp [EnergyData.Nζ, (h.kernel t).2.2.2.2, h.zeta_eq]
  rw [he]
  exact weighted_path_sum a _ _ K _ hK (by positivity) (h.isoN i)
    (fun j => h.coarse_jet hK hR j)

end SigmaModel.WindowRetained
