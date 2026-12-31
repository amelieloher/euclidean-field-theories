module

public import YMFlow.M3.Proofs.Vertex.Ker
public import YMFlow.M3.Proofs.Vertex.FlatW

/-!
# l.vertex, helper: the right side of the gauge identity, multiplied by `q²` and summed over the two links

With `q = k₁·m₁ + k₂·m₂` and `χ_e(0) = 1[e₋ = 0] + 1[e₊ = 0]`: `Σ_{x₁,x₂} K(e₁,e₂)χ_{e₁}(0)q² = 2M_{i₁i₂}(k₂)`, `M` the second moment of
`ker_moment`: the two positions of `e₁` give `q = ±c + k₂·r`, and `ΣK = 0` (`chi_sum`); by symmetry the same for `e₂` (`chi_sum'`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Vertex

open YMFlow

/-- `k₁·m₁ + k₂·m₂`. -/
def qf (k₁ k₂ : Dir → ℝ) (i₁ i₂ : Dir) (x : Pt ℤ × Pt ℤ) : ℝ :=
  ∑ a, (k₁ a * midpt (x.1, i₁) a + k₂ a * midpt (x.2, i₂) a)

/-- The second moment of the kernel. -/
def Mq (i₁ i₂ : Dir) (k : Dir → ℝ) : ℝ := -2 * ((∑ a, k a ^ 2) * (if i₁ = i₂ then 1 else 0) - k i₁ * k i₂)

theorem midpt_add (z p : Pt ℤ) (i a : Dir) : midpt (z + p, i) a = midpt (z, i) a + (p a : ℝ) :=
  congrFun (Lib.Taylor.midpt_shL_Ward p (z, i)) a

theorem qf_shift (k₁ k₂ : Dir → ℝ) (i₁ i₂ : Dir) (p z : Pt ℤ) :
    qf k₁ k₂ i₁ i₂ (p, z + p) = (∑ a, (k₁ a + k₂ a) * midpt (p, i₁) a) + rk i₁ i₂ k₂ z := by
  unfold qf rk
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := midpt_add 0 p i₁ a
  rw [zero_add] at h
  simp only [midpt_add z p i₂ a, h]
  ring

variable {Kq : Kern} {ν C₀ : ℝ}

theorem summable_shifted (hν : 0 < ν) (hw : Kq.wnorm ν ≤ ENNReal.ofReal C₀) (i₁ i₂ : Dir) (k : Dir → ℝ) (c : ℝ) :
    Summable fun z : Pt ℤ => Kq (0, i₁) (z, i₂) * (c + rk i₁ i₂ k z) ^ 2 := by
  refine Summable.of_norm_bounded ((ker_weight hν hw i₁ i₂).mul_left ((|c| + ∑ a, |k a|) ^ 2)) fun z => ?_
  set u : ℝ := (ldist ((0, i₁) : Link ℤ) (z, i₂) : ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have h1 : |c + rk i₁ i₂ k z| ≤ (|c| + ∑ a, |k a|) * (1 + u) := by
    refine (abs_add_le _ _).trans ?_
    nlinarith [abs_rk_le i₁ i₂ k z, mul_nonneg (abs_nonneg c) hu]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (le_of_eq ?_)
  ring

theorem moment_two (hν : 0 < ν) (hw : Kq.wnorm ν ≤ ENNReal.ofReal C₀) (hM : Kq.HasMaxwell 1) (i₁ i₂ : Dir)
    (k : Dir → ℝ) (c : ℝ) : (∑' z : Pt ℤ, Kq (0, i₁) (z, i₂) * (c + rk i₁ i₂ k z) ^ 2) +
      (∑' z : Pt ℤ, Kq (0, i₁) (z, i₂) * (-c + rk i₁ i₂ k z) ^ 2) = 2 * Mq i₁ i₂ k := by
  have h0 := summable_shifted hν hw i₁ i₂ k 0
  simp only [zero_add] at h0
  rw [← (summable_shifted hν hw i₁ i₂ k c).tsum_add (summable_shifted hν hw i₁ i₂ k (-c))]
  have e : ∀ z : Pt ℤ, Kq (0, i₁) (z, i₂) * (c + rk i₁ i₂ k z) ^ 2 + Kq (0, i₁) (z, i₂) * (-c + rk i₁ i₂ k z) ^ 2 =
      2 * c ^ 2 * Kq (0, i₁) (z, i₂) + 2 * (Kq (0, i₁) (z, i₂) * rk i₁ i₂ k z ^ 2) := fun z => by ring
  rw [tsum_congr e, ((hM.1 i₁ i₂).of_abs.mul_left _).tsum_add (h0.mul_left 2), tsum_mul_left, tsum_mul_left,
    ker_sum0 hM, ker_moment hν hw hM, Mq]
  ring

theorem half_sum (hT : Kq.TransInv) (hν : 0 < ν) (hw : Kq.wnorm ν ≤ ENNReal.ofReal C₀) (i₁ i₂ : Dir)
    (k₁ k₂ : Dir → ℝ) (p : Pt ℤ) :
    HasSum (fun x : Pt ℤ × Pt ℤ => if x.1 = p then Kq (x.1, i₁) (x.2, i₂) * qf k₁ k₂ i₁ i₂ x ^ 2 else 0)
      (∑' z : Pt ℤ, Kq (0, i₁) (z, i₂) * ((∑ a, (k₁ a + k₂ a) * midpt (p, i₁) a) + rk i₁ i₂ k₂ z) ^ 2) := by
  let g : Pt ℤ → Pt ℤ × Pt ℤ := fun z => (p, z + p)
  have hg : Function.Injective g := fun z z' h => add_right_cancel (congrArg Prod.snd h)
  have hoff : ∀ x ∉ Set.range g,
      (if x.1 = p then Kq (x.1, i₁) (x.2, i₂) * qf k₁ k₂ i₁ i₂ x ^ 2 else 0) = 0 := by
    intro x hx
    refine if_neg fun h => hx ⟨x.2 - p, ?_⟩
    exact Prod.ext h.symm (sub_add_cancel _ _)
  refine (hg.hasSum_iff hoff).1 ?_
  have e : ((fun x : Pt ℤ × Pt ℤ => if x.1 = p then Kq (x.1, i₁) (x.2, i₂) * qf k₁ k₂ i₁ i₂ x ^ 2 else 0) ∘ g) =
      fun z => Kq (0, i₁) (z, i₂) * ((∑ a, (k₁ a + k₂ a) * midpt (p, i₁) a) + rk i₁ i₂ k₂ z) ^ 2 := by
    funext z
    have h := hT p (0, i₁) (z, i₂)
    simp only [zero_add] at h
    simp only [Function.comp_apply, g, if_true, qf_shift, h]
  rw [e]
  exact (summable_shifted hν hw i₁ i₂ k₂ _).hasSum

/-- **The sum with the gauge parameter at an end of `e₁`.** -/
theorem chi_sum (hT : Kq.TransInv) (hν : 0 < ν) (hw : Kq.wnorm ν ≤ ENNReal.ofReal C₀) (hM : Kq.HasMaxwell 1)
    (i₁ i₂ : Dir) (k₁ k₂ : Dir → ℝ) :
    HasSum (fun x : Pt ℤ × Pt ℤ => Kq (x.1, i₁) (x.2, i₂) * chiE (x.1, i₁) 0 * qf k₁ k₂ i₁ i₂ x ^ 2)
      (2 * Mq i₁ i₂ k₂) := by
  have h := (half_sum hT hν hw i₁ i₂ k₁ k₂ 0).add (half_sum hT hν hw i₁ i₂ k₁ k₂ (-unit i₁))
  have hc : ∑ a, (k₁ a + k₂ a) * midpt ((-unit i₁ : Pt ℤ), i₁) a = -∑ a, (k₁ a + k₂ a) * midpt ((0 : Pt ℤ), i₁) a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := congrFun (midpt_linkInv ((0 : Pt ℤ), i₁)) a
    simp only [Lib.Torus.flipLink, neg_zero, zero_sub, Pi.neg_apply] at h1
    rw [h1, mul_neg]
  rw [hc, moment_two hν hw hM] at h
  refine h.congr_fun fun x => ?_
  have h2 : (Link.tgt ((x.1, i₁) : Link ℤ) = 0) ↔ (x.1 = -unit i₁) := add_eq_zero_iff_eq_neg
  simp only [chiE, h2]
  split_ifs <;> ring

/-- **The sum with the gauge parameter at an end of `e₂`.** -/
theorem chi_sum' (hT : Kq.TransInv) (hS : Kq.IsSymm) (hν : 0 < ν) (hw : Kq.wnorm ν ≤ ENNReal.ofReal C₀)
    (hM : Kq.HasMaxwell 1) (i₁ i₂ : Dir) (k₁ k₂ : Dir → ℝ) :
    HasSum (fun x : Pt ℤ × Pt ℤ => Kq (x.1, i₁) (x.2, i₂) * chiE (x.2, i₂) 0 * qf k₁ k₂ i₁ i₂ x ^ 2)
      (2 * Mq i₂ i₁ k₁) := by
  have h := (Equiv.prodComm (Pt ℤ) (Pt ℤ)).hasSum_iff.2 (chi_sum hT hν hw hM i₂ i₁ k₂ k₁)
  refine h.congr_fun fun x => ?_
  have hq : qf k₂ k₁ i₂ i₁ x.swap = qf k₁ k₂ i₁ i₂ x := Finset.sum_congr rfl fun a _ => add_comm _ _
  show _ = Kq (x.2, i₂) (x.1, i₁) * chiE (x.2, i₂) 0 * qf k₂ k₁ i₂ i₁ x.swap ^ 2
  rw [hq, hS (x.2, i₂) (x.1, i₁)]

end YMFlow.M3.Proofs.Vertex
