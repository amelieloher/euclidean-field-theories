module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.ContactSquare.Coordinates
public import KPZ.Proofs.Sec05.ContactSquare.KernelBound
import KPZ.Proofs.Sec05.ContactSquare.Separation

/-!
# Endpoint factors in contact coordinates

After taking out the two designated factors in Step 2 of the proof of Proposition 5.13,
each remaining factor couples two distinct center coordinates up to the
small shifts determined by the two differences.
-/

open scoped ENNReal

namespace KPZ.ContactSquare

/-- The designated pair for one contact. -/
@[expose] public def designatedPair {m n : ℕ} (e : ContactLabels m ≃ Fin n) (j : Fin 2) :
    Fin n × Fin n := (e (.inl j), e (.inr (.inl j)))

/-- The pairs left after removing the two designated contacts. -/
@[expose] public def otherPairs {m n : ℕ} (e : ContactLabels m ≃ Fin n) :
    Finset (Fin n × Fin n) :=
  ((Finset.univ.filter fun p => p.1 < p.2).erase (designatedPair e 0)).erase (designatedPair e 1)

public theorem otherPairs_mem {m n : ℕ} {e : ContactLabels m ≃ Fin n} {p : Fin n × Fin n}
    (hp : p ∈ otherPairs e) :
    p.1 < p.2 ∧ p ≠ designatedPair e 0 ∧ p ≠ designatedPair e 1 := by
  obtain ⟨h₁, hp⟩ := Finset.mem_erase.mp hp
  obtain ⟨h₀, hp⟩ := Finset.mem_erase.mp hp
  exact ⟨(Finset.mem_filter.mp hp).2, h₀, h₁⟩

private theorem designated_difference {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) (j : Fin 2) :
    contactPositions e y z (designatedPair e j).1 -
      contactPositions e y z (designatedPair e j).2 = z j := by
  simp only [designatedPair, contactPositions, Equiv.symm_apply_apply]
  module

private theorem designatedPair_ne {m n : ℕ} (e : ContactLabels m ≃ Fin n) :
    designatedPair e 0 ≠ designatedPair e 1 := by
  intro h
  have H := e.injective (congrArg Prod.fst h)
  simp only [Sum.inl.injEq, Fin.zero_ne_one] at H

/-- Take the two prescribed factors out of the endpoint product. -/
public theorem endpointFactors_eq_contacts {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (he : ∀ j : Fin 2, e (.inl j) < e (.inr (.inl j)))
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane)
    (hshort : ∀ j, 2 * ‖z j‖ ≤ l.toReal) (hz : ∀ j, ‖z j‖ ≤ 1) :
    let X := contactPositions e y z
    endpointFactors η d v l X =
      gammaFactor η d v ‖z 0‖ * gammaFactor η d v ‖z 1‖ *
      ∏ p ∈ otherPairs e, gammaFactor η d v (min (torusNorm l (X p.1 - X p.2)) 1) := by
  intro X
  let W (p : Fin n × Fin n) := gammaFactor η d v (min (torusNorm l (X p.1 - X p.2)) 1)
  have heW (j : Fin 2) : W (designatedPair e j) = gammaFactor η d v ‖z j‖ := by
    unfold W
    change gammaFactor η d v (min (torusNorm l (contactPositions e y z (designatedPair e j).1 -
      contactPositions e y z (designatedPair e j).2)) 1) = _
    rw [designated_difference, torusNorm_eq_norm_of_short (hshort j), min_eq_left (hz j)]
  let S := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  have hm (j : Fin 2) : designatedPair e j ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he j⟩
  have h₁ : designatedPair e 1 ∈ S.erase (designatedPair e 0) :=
    Finset.mem_erase.mpr ⟨(designatedPair_ne e).symm, hm 1⟩
  change (∏ p ∈ S, W p) =
    gammaFactor η d v ‖z 0‖ * gammaFactor η d v ‖z 1‖ * ∏ p ∈ otherPairs e, W p
  rw [← Finset.mul_prod_erase _ W (hm 0), ← Finset.mul_prod_erase _ W h₁, heW 0, heW 1]
  rw [mul_assoc]
  rfl

public theorem gammaFactor_antitone {η : Mollifier} {u₀ d v : ℝ} (hw : WeakCoupling η u₀ d v) :
    Antitone (gammaFactor η d v) := by
  intro a b hab
  unfold gammaFactor
  have hmax := max_le_max hab (le_refl d)
  have ha := hw.d_pos.trans_le (le_max_right a d)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.log_le_log (one_div_pos.mpr (ha.trans_le hmax)) (one_div_le_one_div_of_le ha hmax))
    (div_nonneg hw.coupling_pos.le (by positivity))) _

/-- On the separated cylinder the profile quotient of the outgoing endpoint product
is bounded uniformly by a fixed power of the logarithm of the cylinder radius. -/
public theorem endpointFactors_quotient_le {η : Mollifier} {d v : ℝ}
    (hw : WeakCoupling η (2 * Real.pi) d v) {χ : Plane → ℝ}
    (hχ : ∀ x : Plane, ‖x‖ ≤ 1 → gammaFactor η d v ‖x‖ ≤ χ x)
    {l : ℝ≥0∞} (hl : 1 ≤ l.toReal) {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (he : ∀ j : Fin 2, e (.inl j) < e (.inr (.inl j))) {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1 / 16) {y₀ y : Fin (2 + m) → Plane} {z : Fin 2 → Plane}
    (hy : ∀ i, ‖y i - y₀ i‖ < r) (hz : ∀ j, ‖z j‖ < r)
    (hsep : ∀ i j, i ≠ j → 10 * r < torusNorm l (y₀ i - y₀ j)) :
    0 < χ (z 0) * χ (z 1) ∧ endpointFactors η d v l (contactPositions e y z) /
      (χ (z 0) * χ (z 1)) ≤ (1 + |Real.log r|) ^ (otherPairs e).card := by
  have hshort (j) : 2 * ‖z j‖ ≤ l.toReal := by linarith [hz j]
  have hz₁ (j) : ‖z j‖ ≤ 1 := by linarith [hz j]
  have hχ₁ (j) := (KPZ.one_le_gammaFactor hw (hz₁ j)).trans (hχ (z j) (hz₁ j))
  have hχpos (j) := zero_lt_one.trans_le (hχ₁ j)
  refine ⟨mul_pos (hχpos 0) (hχpos 1), ?_⟩
  let X := contactPositions e y z
  have hγ : gammaFactor η d v r ≤ 1 + |Real.log r| := by
    unfold gammaFactor
    have hc := (div_le_one₀ (by positivity : 0 < 2 * Real.pi)).2 hw.coupling_le
    have hm : 0 < max r d := hr.trans_le (le_max_left _ _)
    have hlog := Real.log_le_log (one_div_pos.mpr hm) (one_div_le_one_div_of_le hr (le_max_left _ _))
    have hlog₀ := Real.log_nonneg ((le_div_iff₀ hm).2 (by
      simpa only [one_mul] using max_le (by linarith) hw.d_le_one))
    have hh := (mul_le_of_le_one_left hlog₀ hc).trans hlog
    rw [show Real.log (1 / r) = |Real.log r| by
      rw [one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos hr.le (by linarith))]] at hh
    exact add_le_add_right hh _
  have hprod :
      (∏ p ∈ otherPairs e, gammaFactor η d v (min (torusNorm l (X p.1 - X p.2)) 1)) ≤
        (1 + |Real.log r|) ^ (otherPairs e).card := by
    rw [← Finset.prod_const (s := otherPairs e)]
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans
      (KPZ.one_le_gammaFactor hw (min_le_right _ _))) fun p hp => ?_
    obtain ⟨hp', hp₀, hp₁⟩ := otherPairs_mem hp
    have hn := contact_cylinder_separated e he l hr hy hz hsep hp' hp₀ hp₁
    exact (gammaFactor_antitone hw (le_min hn.le (by linarith))).trans hγ
  rw [endpointFactors_eq_contacts e he y z hshort hz₁]
  apply (div_le_iff₀ (mul_pos (hχpos 0) (hχpos 1))).mpr
  rw [mul_comm _ (χ _ * χ _)]
  exact mul_le_mul (mul_le_mul (hχ _ (hz₁ 0)) (hχ _ (hz₁ 1))
    (zero_le_one.trans (KPZ.one_le_gammaFactor hw (hz₁ 1))) (hχpos 0).le) hprod
    (Finset.prod_nonneg fun _ _ => zero_le_one.trans (
      KPZ.one_le_gammaFactor hw (min_le_right _ _)))
    (mul_nonneg (hχpos 0).le (hχpos 1).le)

end KPZ.ContactSquare
