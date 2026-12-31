module

public import YMFlow.M2.Proofs.FixedField.P2.FwWard
public import YMFlow.M2.Proofs.FixedField.P2.Fub
public import YMFlow.M2.Proofs.FixedField.P2.Dens
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Series.Series01

/-!
# l.fixedfield (i), helper: `Σ_{e,e'} 𝔣^W(e,e')[A_e, A_{e'}]` as pairings

For fields `x(e, ·)`, `y(e, ·)` with `Σ_{e,g} e^{-c|g|}|x(e,g)| < ∞`:
`Σ_{e,e'} Q_D(x(e,·), y(e',·)) = Q_D(Σ_e x(e,·), Σ_e y(e,·))` (`tsum_Qp_fam`, Fubini and `tsum_bil`). For
`A` of linear growth, `Σ_{e₁,e₂} 𝔣^W(e₁,e₂)[A_{e₁}, A_{e₂}] = Σ_z Q_D(JA(·+z), JA(·+z))` (`tsum_FwF`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1

variable {N : ℕ} {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {b : ℕ} {CJ c₁ : ℝ} {D : Form N 2} {c M : ℝ}

/-- The pointwise bound of the terms of the pairings. -/
theorem abs_term_le (hD : Dec2 D c M) (g g' : Link ℤ) (a a' : Lie N) :
    |D ![g, g'] ![a, a']| ≤ M * ((Real.exp (-(c * pdist g.1 0)) * ‖a‖) * (Real.exp (-(c * pdist g'.1 0)) * ‖a'‖)) := by
  refine (abs_cmm2_le _ _ _).trans ?_
  have h1 := hD g g'
  have h2 : Real.exp (-(c * ((pdist g.1 0 : ℝ) + pdist g'.1 0))) =
      Real.exp (-(c * pdist g.1 0)) * Real.exp (-(c * pdist g'.1 0)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2] at h1
  calc ‖D ![g, g']‖ * ‖a‖ * ‖a'‖ ≤ M * (Real.exp (-(c * pdist g.1 0)) * Real.exp (-(c * pdist g'.1 0))) *
        ‖a‖ * ‖a'‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- The joint summability of the terms of the pairings. -/
theorem summable_terms (hD : Dec2 D c M) {x y : Link ℤ → Field ℤ (Lie N)}
    (hx : Summable fun p : Link ℤ × Link ℤ => Real.exp (-(c * pdist p.2.1 0)) * ‖x p.1 p.2‖)
    (hy : Summable fun p : Link ℤ × Link ℤ => Real.exp (-(c * pdist p.2.1 0)) * ‖y p.1 p.2‖)
    {T : (Link ℤ × Link ℤ) × (Link ℤ × Link ℤ) → ℝ}
    (hT : ∀ q, T q = D ![q.2.1, q.2.2] ![x q.1.1 q.2.1, y q.1.2 q.2.2]) : Summable T := by
  have hB := (Equiv.prodProdProdComm (Link ℤ) (Link ℤ) (Link ℤ) (Link ℤ)).summable_iff.2
    (Summable.mul_of_nonneg hx hy (fun p => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (fun p => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
  refine Summable.of_norm_bounded (hB.mul_left M) fun q => ?_
  rw [Real.norm_eq_abs, hT]
  exact abs_term_le hD _ _ _ _

theorem summable_slice {x : Link ℤ → Field ℤ (Lie N)}
    (hx : Summable fun p : Link ℤ × Link ℤ => Real.exp (-(c * pdist p.2.1 0)) * ‖x p.1 p.2‖) (g : Link ℤ) :
    Summable fun e => ‖x e g‖ := by
  have h := (hx.prod_symm.prod_factor g).mul_left (Real.exp (c * pdist g.1 0))
  refine h.congr fun e => ?_
  simp only [Prod.swap_prod_mk]
  rw [← mul_assoc, ← Real.exp_add]; simp

/-- **Fubini for the pairing.** -/
theorem tsum_Qp_fam (hD : Dec2 D c M) {x y : Link ℤ → Field ℤ (Lie N)}
    (hx : Summable fun p : Link ℤ × Link ℤ => Real.exp (-(c * pdist p.2.1 0)) * ‖x p.1 p.2‖)
    (hy : Summable fun p : Link ℤ × Link ℤ => Real.exp (-(c * pdist p.2.1 0)) * ‖y p.1 p.2‖) :
    ∑' ee : Link ℤ × Link ℤ, Qp D (x ee.1) (y ee.2) =
      Qp D (fun g => ∑' e, x e g) (fun g => ∑' e, y e g) := by
  obtain ⟨T, hTd⟩ : ∃ T : (Link ℤ × Link ℤ) × (Link ℤ × Link ℤ) → ℝ,
      ∀ q, T q = D ![q.2.1, q.2.2] ![x q.1.1 q.2.1, y q.1.2 q.2.2] := ⟨_, fun _ => rfl⟩
  have hT := summable_terms hD hx hy hTd
  have e1 : ∑' ee : Link ℤ × Link ℤ, Qp D (x ee.1) (y ee.2) = ∑' ee, ∑' gg, T (ee, gg) := by
    unfold Qp
    simp only [hTd]
  have e2 : ∑' ee : Link ℤ × Link ℤ, ∑' gg : Link ℤ × Link ℤ, T (ee, gg) =
      ∑' gg : Link ℤ × Link ℤ, ∑' ee : Link ℤ × Link ℤ, T (ee, gg) :=
    (Summable.tsum_comm (f := fun ee gg => T (ee, gg)) hT).symm
  rw [e1, e2]
  unfold Qp
  refine tsum_congr fun gg => ?_
  have e3 : ∀ ee : Link ℤ × Link ℤ, T (ee, gg) = D ![gg.1, gg.2] ![x ee.1 gg.1, y ee.2 gg.2] := fun ee => hTd _
  rw [tsum_congr e3]
  show _ = D ![gg.1, gg.2] ![∑' e, x e gg.1, ∑' e, y e gg.2]
  have h : ∑' ee : Link ℤ × Link ℤ, D ![gg.1, gg.2] ![x ee.1 gg.1, y ee.2 gg.2] =
      D ![gg.1, gg.2] ![∑' e, x e gg.1, ∑' e, y e gg.2] :=
    tsum_bil D ![gg.1, gg.2] (x := fun e => x e gg.1) (y := fun e => y e gg.2)
      (summable_slice hx gg.1) (summable_slice hy gg.2)
  exact h

/-- The pairings are summable over the pairs of links. -/
theorem summable_Qp_fam (hD : Dec2 D c M) {x y : Link ℤ → Field ℤ (Lie N)}
    (hx : Summable fun p : Link ℤ × Link ℤ => Real.exp (-(c * pdist p.2.1 0)) * ‖x p.1 p.2‖)
    (hy : Summable fun p : Link ℤ × Link ℤ => Real.exp (-(c * pdist p.2.1 0)) * ‖y p.1 p.2‖) :
    Summable fun ee : Link ℤ × Link ℤ => Qp D (x ee.1) (y ee.2) := by
  obtain ⟨T, hTd⟩ : ∃ T : (Link ℤ × Link ℤ) × (Link ℤ × Link ℤ) → ℝ,
      ∀ q, T q = D ![q.2.1, q.2.2] ![x q.1.1 q.2.1, y q.1.2 q.2.2] := ⟨_, fun _ => rfl⟩
  have hT := summable_terms hD hx hy hTd
  have e1 : (fun ee : Link ℤ × Link ℤ => Qp D (x ee.1) (y ee.2)) = fun ee => ∑' gg, T (ee, gg) := by
    funext ee
    unfold Qp
    simp only [hTd]
  rw [e1]
  exact hT.prod

/-- The decay of the fields `J(·+z, e)A_e` for `A` of linear growth. -/
theorem summable_jf_fam (hc : 0 < c) (hJ : JBound Ustar b CJ c₁) {A : Field ℤ (Lie N)} {CA : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ CA * (1 + pdist e.1 0)) (z : Dir → Fin b) :
    Summable fun p : Link ℤ × Link ℤ => Real.exp (-(c * pdist p.2.1 0)) * ‖jf Ustar z p.1 (A p.1) p.2‖ := by
  obtain ⟨hCJ, hc₁, hJb⟩ := hJ
  set m := min c c₁ / 2
  have hm : 0 < m := by positivity
  have hmc : 2 * m ≤ c := by simp only [m]; linarith [min_le_left c c₁]
  have hmc₁ : 2 * m ≤ c₁ := by simp only [m]; linarith [min_le_right c c₁]
  have hs := (Summable.mul_of_nonneg (summable_link_pow_exp hm 1) (Lib.Series.summable_exp_link hm)
    (fun _ => by positivity) (fun _ => by positivity)).mul_left (CJ * |CA| * Real.exp (m * b))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) hs
  have h1 : ‖jf Ustar z p.1 (A p.1) p.2‖ ≤
      CJ * Real.exp (-(c₁ * pdist (cellZ b (Lib.Misc.tl (cpt z) p.2).1) p.1.1)) * (|CA| * (1 + pdist p.1.1 0)) := by
    simp only [jf]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hJb _ _) ((hA _).trans ?_)
      (norm_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h2 := exp_decay_le hm.le hmc hmc₁ z p.2 p.1
  calc Real.exp (-(c * pdist p.2.1 0)) * ‖jf Ustar z p.1 (A p.1) p.2‖
      ≤ Real.exp (-(c * pdist p.2.1 0)) *
          (CJ * Real.exp (-(c₁ * pdist (cellZ b (Lib.Misc.tl (cpt z) p.2).1) p.1.1)) * (|CA| * (1 + pdist p.1.1 0))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = CJ * |CA| * (1 + pdist p.1.1 0) * (Real.exp (-(c * pdist p.2.1 0)) *
          Real.exp (-(c₁ * pdist (cellZ b (Lib.Misc.tl (cpt z) p.2).1) p.1.1))) := by ring
    _ ≤ CJ * |CA| * (1 + pdist p.1.1 0) * (Real.exp (m * b) * Real.exp (-(m * pdist p.1.1 0)) *
          Real.exp (-(m * pdist p.2.1 0))) := by gcongr
    _ = CJ * |CA| * Real.exp (m * b) * ((1 + (pdist p.1.1 0 : ℝ)) ^ 1 * Real.exp (-(m * pdist p.1.1 0)) *
          Real.exp (-(m * pdist p.2.1 0))) := by ring

/-- The `Fin 2`-tuples of links as pairs. -/
theorem tsum_fin2 (F : Link ℤ → Link ℤ → ℝ) :
    ∑' es : Fin 2 → Link ℤ, F (es 0) (es 1) = ∑' ee : Link ℤ × Link ℤ, F ee.1 ee.2 :=
  (piFinTwoEquiv fun _ => Link ℤ).tsum_eq fun ee => F ee.1 ee.2

/-- **`Σ_{e₁,e₂} 𝔣^W(e₁,e₂)[A_{e₁}, A_{e₂}] = Σ_z Q_D(JA(·+z), JA(·+z))`.** -/
theorem tsum_FwF (hD : Dec2 D c M) (hc : 0 < c) (hJ : JBound Ustar b CJ c₁) {A : Field ℤ (Lie N)} {CA : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ CA * (1 + pdist e.1 0)) :
    ∑' es : Fin 2 → Link ℤ, FwF D Ustar b es (fun i => A (es i)) =
      ∑ z : Dir → Fin b, Qp D (fun g => ∑' e, jf Ustar z e (A e) g) (fun g => ∑' e, jf Ustar z e (A e) g) := by
  obtain ⟨G, hG⟩ : ∃ G : Link ℤ → Link ℤ → ℝ, ∀ e₁ e₂, G e₁ e₂ =
      ∑ z : Dir → Fin b, Qp D (jf Ustar z e₁ (A e₁)) (jf Ustar z e₂ (A e₂)) := ⟨_, fun _ _ => rfl⟩
  have e1 : ∀ es : Fin 2 → Link ℤ, FwF D Ustar b es (fun i => A (es i)) = G (es 0) (es 1) := fun es => by
    rw [FwF_apply hD hc hJ, hG]
    simp only [Bw]
  rw [tsum_congr e1, tsum_fin2 G]
  simp only [hG]
  have hsz : ∀ z : Dir → Fin b, Summable fun ee : Link ℤ × Link ℤ =>
      Qp D (jf Ustar z ee.1 (A ee.1)) (jf Ustar z ee.2 (A ee.2)) := fun z =>
    summable_Qp_fam hD (x := fun e => jf Ustar z e (A e)) (y := fun e => jf Ustar z e (A e))
      (summable_jf_fam hc hJ hA z) (summable_jf_fam hc hJ hA z)
  rw [Summable.tsum_finsetSum fun z _ => hsz z]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact tsum_Qp_fam hD (x := fun e => jf Ustar z e (A e)) (y := fun e => jf Ustar z e (A e))
    (summable_jf_fam hc hJ hA z) (summable_jf_fam hc hJ hA z)

end YMFlow.M2.Proofs.FixedField.P2
