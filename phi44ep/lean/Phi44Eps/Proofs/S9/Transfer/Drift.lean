module

public import Phi44Eps.Proofs.S9.Transfer.Trace
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The derivatives of the drift

`driftTerm Q W T I` is the term of `jetDrift Q W T` for the set `I`: `∑_{y₁,y₂} Q(y₁-y₂) ∂^{|I|+1}W(h)[q_I,δ_{y₁}] ∂^{|I^c|+1}T(h)[q_{I^c},δ_{y₂}]`. If `Q` and the values of `W` decay faster than a sufficiently large power of the diameter, then the term is controlled with nearly the
power of `T`.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {n : ℕ}

@[expose] noncomputable def driftTerm (Q : Site → ℝ) (W T : SourceJet) (I : Finset (Fin n)) (h : Field) (q : Fin n → Field) (y : Site × Site) : ℝ :=
  Q (y.1 - y.2) * W (I.card + 1) h (subfamilySnoc q I (Pi.single y.1 1)) * T (Iᶜ.card + 1) h (subfamilySnoc q Iᶜ (Pi.single y.2 1))

theorem jetDrift_eq (Q : Site → ℝ) (W T : SourceJet) (h : Field) (q : Fin n → Field) : jetDrift Q W T n h q = ∑ I : Finset (Fin n), ∑' y, driftTerm Q W T I h q y := rfl

/-- The sites `x_I` and one more site. -/
@[expose] def subSites (x : Fin n → Site) (I : Finset (Fin n)) (y : Site) : Fin (I.card + 1) → Site := Fin.snoc (α := fun _ => Site) (fun j => x (I.orderEmbOfFin rfl j)) y

theorem subfamilySnoc_deltas (x : Fin n → Site) (I : Finset (Fin n)) (y : Site) : subfamilySnoc (deltas x) I (Pi.single y 1) = deltas (subSites x I y) := (deltas_snoc _ y).symm

theorem exists_index {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) : ∃ j : Fin I.card, I.orderEmbOfFin rfl j = i := by
  have h : i ∈ Set.range (I.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
  exact h

theorem subSites_index (x : Fin n → Site) (I : Finset (Fin n)) (y : Site) (j : Fin I.card) : subSites x I y j.castSucc = x (I.orderEmbOfFin rfl j) := by simp only [subSites, Fin.snoc_castSucc]

theorem subSites_last (x : Fin n → Site) (I : Finset (Fin n)) (y : Site) : subSites x I y (Fin.last _) = y := by simp only [subSites, Fin.snoc_last]

/-- The sites `x` are connected through `y₁` and `y₂`. -/
theorem diam_le_sub (x : Fin n → Site) (I : Finset (Fin n)) (y : Site × Site) : 1 + siteDiam x ≤ (1 + siteDiam (subSites x I y.1)) * siteWeight (y.1 - y.2) * (1 + siteDiam (subSites x Iᶜ y.2)) := by
  set D₁ := siteDiam (subSites x I y.1)
  set D₂ := siteDiam (subSites x Iᶜ y.2)
  have h1 : 0 ≤ D₁ := Metric.diam_nonneg
  have h2 : 0 ≤ D₂ := Metric.diam_nonneg
  have h3 : 0 ≤ siteNorm (y.1 - y.2) := norm_nonneg _
  have hI (i : Fin n) (hi : i ∈ I) : ‖siteToSpace (x i) - siteToSpace y.1‖ ≤ D₁ := by
    obtain ⟨j, hj⟩ := exists_index hi
    have := Derivatives.norm_sub_le_configDiam (fun i => siteToSpace (subSites x I y.1 i)) j.castSucc (Fin.last _)
    rwa [subSites_index, subSites_last, hj] at this
  have hI' (i : Fin n) (hi : i ∉ I) : ‖siteToSpace (x i) - siteToSpace y.2‖ ≤ D₂ := by
    obtain ⟨j, hj⟩ := exists_index (Finset.mem_compl.2 hi)
    have := Derivatives.norm_sub_le_configDiam (fun i => siteToSpace (subSites x Iᶜ y.2 i)) j.castSucc (Fin.last _)
    rwa [subSites_index, subSites_last, hj] at this
  have h4 : siteDiam x ≤ D₁ + siteNorm (y.1 - y.2) + D₂ := by
    refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [siteNorm_sub] at *
    -- `diam` of the family is attained at two of the sites; distances to `y₁`, `y₂`
    have hd1 (i j : Fin n) (hi : i ∈ I) (hj : j ∈ I) : ‖siteToSpace (x i) - siteToSpace (x j)‖ ≤ D₁ := by
      obtain ⟨i', hi'⟩ := exists_index hi
      obtain ⟨j', hj'⟩ := exists_index hj
      have := Derivatives.norm_sub_le_configDiam (fun i => siteToSpace (subSites x I y.1 i)) i'.castSucc j'.castSucc
      rwa [subSites_index, subSites_index, hi', hj'] at this
    have hd2 (i j : Fin n) (hi : i ∉ I) (hj : j ∉ I) : ‖siteToSpace (x i) - siteToSpace (x j)‖ ≤ D₂ := by
      obtain ⟨i', hi'⟩ := exists_index (Finset.mem_compl.2 hi)
      obtain ⟨j', hj'⟩ := exists_index (Finset.mem_compl.2 hj)
      have := Derivatives.norm_sub_le_configDiam (fun i => siteToSpace (subSites x Iᶜ y.2 i)) i'.castSucc j'.castSucc
      rwa [subSites_index, subSites_index, hi', hj'] at this
    have hd3 (i j : Fin n) (hi : i ∈ I) (hj : j ∉ I) : ‖siteToSpace (x i) - siteToSpace (x j)‖ ≤ D₁ + ‖siteToSpace y.1 - siteToSpace y.2‖ + D₂ := by
      have a1 := hI i hi
      have a2 := hI' j hj
      rw [norm_sub_rev] at a2
      calc _ = ‖(siteToSpace (x i) - siteToSpace y.1) + (siteToSpace y.1 - siteToSpace y.2) + (siteToSpace y.2 - siteToSpace (x j))‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a1 le_rfl)) a2)
    rw [dist_eq_norm]
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · linarith [hd1 i j hi hj]
    · exact hd3 i j hi hj
    · rw [norm_sub_rev]; exact hd3 j i hj hi
    · linarith [hd2 i j hi hj]
  have h5 : siteWeight (y.1 - y.2) = 1 + siteNorm (y.1 - y.2) := rfl
  rw [h5]
  nlinarith [mul_nonneg h1 h3, mul_nonneg h1 h2, mul_nonneg h3 h2, mul_nonneg (mul_nonneg h1 h3) h2]

/-- The comparison of the powers. -/
private theorem drift_algebra {X Y d D v w : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hd : 1 ≤ d) (hD : 1 ≤ D) (hv : 0 ≤ v) (hw : 0 < w) (h1 : D ≤ X * d * Y) (h2 : v ≤ w * X * d) {s N' M NX NY : ℕ} (e1 : s + N' + 4 ≤ NX) (e2 : s + N' + 4 ≤ M) (e3 : N' ≤ NY) :
    (d ^ M)⁻¹ * (X ^ NX)⁻¹ * v ^ s * (Y ^ NY)⁻¹ ≤ w ^ s * (D ^ N')⁻¹ * ((X ^ 4)⁻¹ * (d ^ 4)⁻¹) := by
  have hX0 := one_pos.trans_le hX
  have hY0 := one_pos.trans_le hY
  have hd0 := one_pos.trans_le hd
  have hD0 := one_pos.trans_le hD
  have h3 : v ^ s ≤ w ^ s * X ^ s * d ^ s := by rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ hv h2 s
  have h4 : D ^ N' ≤ X ^ N' * d ^ N' * Y ^ N' := by rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ hD0.le h1 N'
  have h5 : v ^ s * D ^ N' * X ^ 4 * d ^ 4 ≤ w ^ s * (d ^ M * X ^ NX * Y ^ NY) := by
    calc _ ≤ w ^ s * X ^ s * d ^ s * (X ^ N' * d ^ N' * Y ^ N') * X ^ 4 * d ^ 4 := by gcongr
      _ = w ^ s * (d ^ (s + N' + 4) * X ^ (s + N' + 4) * Y ^ N') := by ring
      _ ≤ _ := by gcongr
  have e : (d ^ M)⁻¹ * (X ^ NX)⁻¹ * v ^ s * (Y ^ NY)⁻¹ = v ^ s / (d ^ M * X ^ NX * Y ^ NY) := by
    rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
  have e' : w ^ s * (D ^ N')⁻¹ * ((X ^ 4)⁻¹ * (d ^ 4)⁻¹) = w ^ s / (D ^ N' * X ^ 4 * d ^ 4) := by
    rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
  rw [e, e', div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = v ^ s * D ^ N' * X ^ 4 * d ^ 4 := by ring
    _ ≤ _ := h5

variable {N M NW u p : ℕ} {C CW κ A : ℝ}

/-- **The terms of the drift at the functions `δ_x`.** -/
theorem drift_term_le {W T : SourceJet} (hW : ∀ m, m ≤ n → JetBound W (m + 1) NW u CW) (hT : ∀ m, m ≤ n → JetBound T (m + 1) (u + N + 4) p C) (hNW : p + N + 4 ≤ NW) (hM : u + p + N + 4 ≤ M) {Q : Site → ℝ} (hQ : ∀ y, |Q y| ≤ κ * (siteWeight y ^ M)⁻¹)
    (hA : 1 ≤ A) {h : Field} (hh : GrowsBy A h) (I : Finset (Fin n)) (x : Fin n → Site) (i : Fin n) (y : Site × Site) :
    |driftTerm Q W T I h (deltas x) y| ≤ κ * CW * C * A ^ (u + p) * (siteWeight (x i) ^ (u + p) * ((1 + siteDiam x) ^ N)⁻¹) * (decay4 (y.1 - x i) * decay4 (y.1 - y.2) + decay4 (y.2 - x i) * decay4 (y.1 - y.2)) := by
  have hcard (J : Finset (Fin n)) : J.card ≤ n := by simpa using Finset.card_le_univ J
  have bW := (hW _ (hcard I)).bound A hA h hh (subSites x I y.1)
  have bT := (hT _ (hcard Iᶜ)).bound A hA h hh (subSites x Iᶜ y.2)
  have hCW := (hW 0 (Nat.zero_le _)).nonneg
  have hC := (hT 0 (Nat.zero_le _)).nonneg
  set X := 1 + siteDiam (subSites x I y.1) with hXdef
  set Y := 1 + siteDiam (subSites x Iᶜ y.2) with hYdef
  set d := siteWeight (y.1 - y.2)
  set D := 1 + siteDiam x
  set w := siteWeight (x i)
  have hX : 1 ≤ X := one_le_diam _
  have hY : 1 ≤ Y := one_le_diam _
  have hd : 1 ≤ d := one_le_weight _
  have hD : 1 ≤ D := one_le_diam _
  have hw : 1 ≤ w := one_le_weight _
  have hw0 := one_pos.trans_le hw
  have hA0 := one_pos.trans_le hA
  have hκ : 0 ≤ κ := by
    have := (abs_nonneg _).trans (hQ 0)
    exact nonneg_of_mul_nonneg_left this (inv_pos.2 (pow_pos (siteWeight_pos _) _))
  have hDle : D ≤ X * d * Y := diam_le_sub x I y
  have hd4 : (d ^ 4)⁻¹ = decay4 (y.1 - y.2) := rfl
  rw [driftTerm, subfamilySnoc_deltas, subfamilySnoc_deltas, abs_mul, abs_mul]
  have hAp : 0 ≤ A ^ u * A ^ p := by positivity
  have hfin {E : ℝ} (hE0 : 0 ≤ E) {tW tT v : ℝ} (hbW : tW ≤ CW * A ^ u * (v ^ u * (X ^ NW)⁻¹)) (hbT : tT ≤ C * A ^ p * (E * (Y ^ (u + N + 4))⁻¹)) (hv : 0 ≤ v) (h0 : 0 ≤ tW) (h0' : 0 ≤ tT) {R : ℝ}
      (hR : (d ^ M)⁻¹ * (X ^ NW)⁻¹ * v ^ u * E * (Y ^ (u + N + 4))⁻¹ ≤ R) : |Q (y.1 - y.2)| * tW * tT ≤ κ * CW * C * A ^ (u + p) * R := by
    calc _ ≤ κ * (d ^ M)⁻¹ * (CW * A ^ u * (v ^ u * (X ^ NW)⁻¹)) * (C * A ^ p * (E * (Y ^ (u + N + 4))⁻¹)) :=
          mul_le_mul (mul_le_mul (hQ _) hbW h0 (by positivity)) hbT h0' (by positivity)
      _ = κ * CW * C * A ^ (u + p) * ((d ^ M)⁻¹ * (X ^ NW)⁻¹ * v ^ u * E * (Y ^ (u + N + 4))⁻¹) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  have hz1 := mul_nonneg (decay4_nonneg (y.1 - x i)) (decay4_nonneg (y.1 - y.2))
  have hz2 := mul_nonneg (decay4_nonneg (y.2 - x i)) (decay4_nonneg (y.1 - y.2))
  have hwD : 0 ≤ w ^ (u + p) * (D ^ N)⁻¹ := by positivity
  rw [mul_assoc (κ * CW * C * A ^ (u + p))]
  by_cases hi : i ∈ I
  · obtain ⟨j, hj⟩ := exists_index hi
    have b1 := bW j.castSucc
    have b2 := bT (Fin.last _)
    rw [subSites_index, hj] at b1
    rw [subSites_last] at b2
    have hdec := inv_diam_le_decay4 (subSites x I y.1) (Fin.last _) j.castSucc
    rw [subSites_last, subSites_index, hj, ← hXdef] at hdec
    have hv : siteWeight y.2 ≤ w * X * d := by
      have a1 := weight_le_mul_sub y.2 y.1
      have a2 := weight_le_mul_sub y.1 (x i)
      have a3 := weight_sub_le_diam (subSites x I y.1) (Fin.last _) j.castSucc
      rw [subSites_last, subSites_index, hj, ← hXdef] at a3
      rw [weight_sub_comm] at a1
      exact a1.trans (mul_le_mul_of_nonneg_right (a2.trans (mul_le_mul_of_nonneg_left a3 hw0.le)) (one_pos.trans_le hd).le)
    refine hfin (pow_nonneg (siteWeight_pos y.2).le p) b1 b2 hw0.le (abs_nonneg _) (abs_nonneg _) ?_
    have key := drift_algebra (N' := N) (s := p) (M := M) (NX := NW) (NY := u + N + 4) hX hY hd hD (siteWeight_pos y.2).le hw0 hDle hv (by omega) (by omega) (by omega)
    calc _ = w ^ u * ((d ^ M)⁻¹ * (X ^ NW)⁻¹ * siteWeight y.2 ^ p * (Y ^ (u + N + 4))⁻¹) := by ring
      _ ≤ w ^ u * (w ^ p * (D ^ N)⁻¹ * (decay4 (y.1 - x i) * decay4 (y.1 - y.2))) := by
        refine mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_left (mul_le_mul hdec le_rfl (by positivity) (decay4_nonneg _)) (by positivity))) (by positivity)
      _ = w ^ (u + p) * (D ^ N)⁻¹ * (decay4 (y.1 - x i) * decay4 (y.1 - y.2)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hwD
  · obtain ⟨j, hj⟩ := exists_index (Finset.mem_compl.2 hi)
    have b1 := bW (Fin.last _)
    have b2 := bT j.castSucc
    rw [subSites_index, hj] at b2
    rw [subSites_last] at b1
    have hdec := inv_diam_le_decay4 (subSites x Iᶜ y.2) (Fin.last _) j.castSucc
    rw [subSites_last, subSites_index, hj, ← hYdef] at hdec
    have hv : siteWeight y.1 ≤ w * Y * d := by
      have a1 := weight_le_mul_sub y.1 y.2
      have a2 := weight_le_mul_sub y.2 (x i)
      have a3 := weight_sub_le_diam (subSites x Iᶜ y.2) (Fin.last _) j.castSucc
      rw [subSites_last, subSites_index, hj, ← hYdef] at a3
      exact a1.trans (mul_le_mul_of_nonneg_right (a2.trans (mul_le_mul_of_nonneg_left a3 hw0.le)) (one_pos.trans_le hd).le)
    refine hfin (pow_nonneg hw0.le p) b1 b2 (siteWeight_pos y.1).le (abs_nonneg _) (abs_nonneg _) ?_
    have key := drift_algebra (N' := N) (s := u) (M := M) (NX := u + N + 4) (NY := NW) hY hX hd hD (siteWeight_pos y.1).le hw0 (hDle.trans_eq (by ring)) hv le_rfl (by omega) (by omega)
    calc _ = w ^ p * ((d ^ M)⁻¹ * (Y ^ (u + N + 4))⁻¹ * siteWeight y.1 ^ u * (X ^ NW)⁻¹) := by ring
      _ ≤ w ^ p * (w ^ u * (D ^ N)⁻¹ * (decay4 (y.2 - x i) * decay4 (y.1 - y.2))) := by
        refine mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_left (mul_le_mul hdec le_rfl (by positivity) (decay4_nonneg _)) (by positivity))) (by positivity)
      _ = w ^ (u + p) * (D ^ N)⁻¹ * (decay4 (y.2 - x i) * decay4 (y.1 - y.2)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hwD

/-- The bound of the terms is summable, with a sum that does not depend on `x`. -/
theorem hasSum_drift (x : Site) (c : ℝ) : HasSum (fun y : Site × Site => c * (decay4 (y.1 - x) * decay4 (y.1 - y.2) + decay4 (y.2 - x) * decay4 (y.1 - y.2))) (c * (2 * (weightSum * weightSum))) := by
  let e₁ : Site × Site ≃ Site × Site := ⟨fun y => (y.1 - x, y.1 - y.2), fun z => (z.1 + x, z.1 + x - z.2), fun y => by simp, fun z => by simp⟩
  let e₂ : Site × Site ≃ Site × Site := ⟨fun y => (y.2 - x, y.1 - y.2), fun z => (z.2 + (z.1 + x), z.1 + x), fun y => by simp, fun z => by simp⟩
  rw [two_mul]
  exact ((hasSum_pair e₁).add (hasSum_pair e₂)).mul_left c

end Phi44Eps.Proofs.Transfer
