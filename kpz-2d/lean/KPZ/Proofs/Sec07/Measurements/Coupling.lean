module

public import KPZ.Proofs.Sec07.Measurements.Series

/-! The two normalized measurements and the reciprocal coupling in
Step 3 of the proof of Proposition 7.5. -/

open Filter Asymptotics
open scoped Topology

namespace KPZ.Measurements

variable {ι : Type*} {F : Filter ι} {u δ : ι → ℝ}

private theorem first_order {f : ι → ℝ} (a : Quadratic F u δ f) (h : a.a₀.value = (fun _ => 1))
    (hu : ∀ᶠ i in F, |u i| ≤ 1) :
    (fun i => f i - 1) =O[F] u := by
  simpa only [h] using a.deviation hu

private theorem next_orders {f : ι → ℝ} (a : Quadratic F u δ f)
    (h : a.a₀.value = (fun _ => 1))
    (hu : ∀ᶠ i in F, 0 < u i ∧ u i ≤ 1 ∧ 0 ≤ δ i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F,
      |f i - 1 - a.a₁.limit * u i - a.a₂.limit * (u i)^2| ≤ C * u i * ((u i)^2 + δ i) := by
  obtain ⟨C, hC, herr⟩ := a.error.exists_pos
  obtain ⟨A, hA, ha⟩ := a.a₁.converges.exists_pos
  obtain ⟨B, hB, hb⟩ := a.a₂.converges.exists_pos
  refine ⟨C+A+B, by positivity, ?_⟩
  filter_upwards [hu, herr.bound, ha.bound, hb.bound] with i hi he ha hb
  have he₁ : |f i - (1 + a.a₁.value i * u i + a.a₂.value i * (u i)^2)| ≤ C * (u i)^3 := by
    simpa only [h, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hi.1.le _)] using he
  have ha₁ : |a.a₁.value i - a.a₁.limit| ≤ A * δ i := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hi.2.2] using ha
  have hb₁ : |a.a₂.value i - a.a₂.limit| ≤ B * δ i := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hi.2.2] using hb
  have hh : f i - 1 - a.a₁.limit * u i - a.a₂.limit * (u i)^2 =
      (f i - (1 + a.a₁.value i * u i + a.a₂.value i * (u i)^2)) +
      (a.a₁.value i - a.a₁.limit) * u i +
      (a.a₂.value i - a.a₂.limit) * (u i)^2 := by ring
  rw [hh]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hi.1, abs_of_nonneg (sq_nonneg (u i))]
  have he₂ := mul_le_mul_of_nonneg_right ha₁ hi.1.le
  have he₃ := mul_le_mul_of_nonneg_right hb₁ (sq_nonneg (u i))
  have hu₂ : (u i)^2 ≤ u i := by nlinarith only [mul_nonneg hi.1.le (sub_nonneg.mpr hi.2.1)]
  have he₄ := mul_le_mul_of_nonneg_left hu₂ (mul_nonneg hB.le hi.2.2)
  nlinarith only [he₁, he₂, he₃, he₄, mul_nonneg hC.le (mul_nonneg hi.1.le hi.2.2),
    mul_nonneg hA.le (pow_nonneg hi.1.le 3), mul_nonneg hB.le (pow_nonneg hi.1.le 3)]

private noncomputable def reciprocalOne {f : ι → ℝ} (a : Quadratic F u δ f)
    (ha : a.a₀.value = (fun _ => 1)) (hal : a.a₀.limit = 1)
    (hu : ∀ᶠ i in F, |u i| ≤ 1) (h : ∀ᶠ i in F, 1/2 ≤ f i) :
    Quadratic F u δ (fun i => (f i)⁻¹) :=
  (a.inv hu one_pos (by norm_num) (by simp [ha])
    (by rw [hal]; exact one_pos) h).replaceConstant (.const 1) (by
      rw [Quadratic.inv_constant]
      simp only [Coefficient.inv, ha, Coefficient.const, inv_one]
      exact EventuallyEq.rfl)

public theorem coupling_estimates {n q z : ι → ℝ}
    (N : Quadratic F u δ n) (Q : Quadratic F u δ q) (Z : Quadratic F u δ z)
    (hn₀ : N.a₀.value = (fun _ => 1)) (hq₀ : Q.a₀.value = (fun _ => 1))
    (hz₀ : Z.a₀.value = (fun _ => 1)) (hql : Q.a₀.limit = 1) (hzl : Z.a₀.limit = 1)
    (hu : ∀ᶠ i in F, 0 < u i ∧ u i ≤ 1 ∧ 0 ≤ δ i) (hut : Tendsto u F (𝓝 0)) :
    ∃ C c₀ c₁ : ℝ, 0 < C ∧ ∀ᶠ i in F,
      0 < q i ∧ 0 < z i ∧ |q i - 1| ≤ C * u i ∧
      |n i - 1| + |z i / (q i)^2 - 1| ≤ C * u i ∧
      |(n i)^3 * (q i)^3 / (z i)^2 - 1 - c₀ * u i - c₁ * (u i)^2| ≤
        C * u i * ((u i)^2 + δ i) := by
  have hu₁ : ∀ᶠ i in F, |u i| ≤ 1 := hu.mono fun _ hi => (abs_of_pos hi.1).symm ▸ hi.2.1
  have hQ := Q.positive hu₁ hut one_pos (by simp [hq₀])
  have hZ := Z.positive hu₁ hut one_pos (by simp [hz₀])
  let Qi := reciprocalOne Q hq₀ hql hu₁ hQ
  let Zi := reciprocalOne Z hz₀ hzl hu₁ hZ
  let Λ := (Z.mul (Qi.mul Qi hu₁) hu₁).replaceConstant (.const 1) (Eventually.of_forall fun i => by
    change Z.a₀.value i * (1 * 1) = 1
    rw [hz₀]
    norm_num)
  let W := N.mul Q hu₁
  let G := ((W.mul (W.mul W hu₁) hu₁).mul (Zi.mul Zi hu₁) hu₁).replaceConstant (.const 1)
    (Eventually.of_forall fun i => by
      change ((N.a₀.value i * Q.a₀.value i) * ((N.a₀.value i * Q.a₀.value i) *
        (N.a₀.value i * Q.a₀.value i))) * (1 * 1) = 1
      rw [hn₀, hq₀]
      norm_num)
  obtain ⟨Cq, hCq, hq⟩ := (first_order Q hq₀ hu₁).exists_pos
  obtain ⟨Cn, hCn, hn⟩ := (first_order N hn₀ hu₁).exists_pos
  obtain ⟨Cl, hCl, hl⟩ := (first_order Λ rfl hu₁).exists_pos
  obtain ⟨Cg, hCg, hg⟩ := next_orders G rfl hu
  let C := Cq + Cn + Cl + Cg
  refine ⟨C, G.a₁.limit, G.a₂.limit, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [hQ, hZ, hu, hq.bound, hn.bound, hl.bound, hg] with i hQ hZ hu hq hn hl hg
  have hq' : 0 < q i := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hQ
  have hz' : 0 < z i := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hZ
  refine ⟨hq', hz', ?_, ?_, ?_⟩
  · rw [Real.norm_eq_abs, Real.norm_of_nonneg hu.1.le] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hu.1.le)
  · rw [Real.norm_eq_abs, Real.norm_of_nonneg hu.1.le] at hn hl
    have he : z i / (q i)^2 = z i * ((q i)⁻¹ * (q i)⁻¹) := by rw [div_eq_mul_inv, ← inv_pow, pow_two]
    rw [he]
    exact (add_le_add hn hl).trans (by
      dsimp only [C]
      nlinarith only [mul_nonneg hCq.le hu.1.le, mul_nonneg hCg.le hu.1.le])
  · have he : (n i)^3 * (q i)^3 / (z i)^2 =
        ((n i * q i) * ((n i * q i) * (n i * q i))) * ((z i)⁻¹ * (z i)⁻¹) := by
      rw [div_eq_mul_inv, ← inv_pow]
      ring
    rw [he]
    exact hg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hu.1.le)
      (add_nonneg (sq_nonneg _) hu.2.2))

end KPZ.Measurements
