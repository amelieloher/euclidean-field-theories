module

public import SigmaModel.Statements.Gap.Annulus
public import SigmaModel.Proofs.Gap.RatioUpgrade.RingTests
public import SigmaModel.Proofs.Gap.RatioUpgrade.RectangleGeometry
public import SigmaModel.Proofs.Gap.ConditionalDensity.Proof
public import SigmaModel.Proofs.Gap.DirectInfluence.Influence
public import SigmaModel.Proofs.Gap.DirectInfluence.BoundarySum
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # GapRatioUpgrade, P2:L6040–6046
Two free rings and the pointwise upgrade from polynomial to inverse-power bounds.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

open Gap

namespace GapRatioUpgrade

private theorem log_near_one {m d : ℝ} (hd : d ≤ 1/2) (hm : |m-1| ≤ d) :
    0 < m ∧ |Real.log m| ≤ 2*d := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hm
  have hd₀ := (abs_nonneg _).trans hm
  have hmp : 0 < m := by linarith
  have hupper := Real.log_le_sub_one_of_pos hmp
  have hlower := Real.log_le_sub_one_of_pos (inv_pos.mpr hmp)
  rw [Real.log_inv] at hlower
  have he : m⁻¹ - 1 ≤ 2*d := by
    rw [inv_eq_one_div, show 1/m - 1 = (1-m)/m by field_simp, div_le_iff₀ hmp]
    nlinarith [mul_nonneg hd₀ (show 0 ≤ 2*m-1 by linarith)]
  exact ⟨hmp, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem log_from_product {x m e d : ℝ}
    (hd : d ≤ 1/2) (hm : |m-1| ≤ d)
    (hl : Real.exp (-e)*m ≤ Real.exp x) (hu : Real.exp x ≤ Real.exp e*m) :
    |x| ≤ e+2*d := by
  obtain ⟨hmp, hlog⟩ := log_near_one hd hm
  rw [← Real.exp_log hmp, ← Real.exp_add, Real.exp_le_exp] at hl hu
  obtain ⟨h₁,h₂⟩ := abs_le.mp hlog
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem polynomial_exp_eventually {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (p M : ℝ) :
    ∀ᶠ t : ℝ in atTop, K*t^p*Real.exp (-c*t) ≤ t^(-M) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p+M) c hc).eventually
    (gt_mem_nhds (show 0 < K⁻¹ from inv_pos.mpr hK))
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with t ht ht₀
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos ht₀ M)
  rw [← Real.rpow_add ht₀, neg_add_cancel, Real.rpow_zero]
  have h₁ : t^(p+M)*Real.exp (-c*t) < K⁻¹ := ht
  calc
    _ = K * (t^(p+M)*Real.exp (-c*t)) := by rw [Real.rpow_add ht₀]; ring
    _ ≤ _ := by rw [← mul_inv_cancel₀ hK.ne']; gcongr

private theorem product_error {t B V p M : ℝ} (ht : 0 < t)
    (hb : 4*B^2*V ≤ t) :
    B*t^p*(B*t^p)*(V*t^(-(M+2*p+1))) ≤ t^(-M)/4 := by
  have h : B^2*V*t⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ ht]
    linarith
  calc
    _ = (B^2*V*t⁻¹)*t^(-M) := by
      calc
        _ = B^2*V*(t^p*t^p*t^(-(M+2*p+1))) := by ring
        _ = B^2*V*(t⁻¹*t^(-M)) := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_neg_one,
            ← Real.rpow_add ht]
          congr 2
          ring
        _ = _ := by ring
    _ ≤ 1/4 * t^(-M) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.le (-M))
    _ = _ := by ring

private theorem longest_scale {w t : ℕ} (D : Rectangle w) {A α : ℝ}
    (hA : 1 ≤ A) (ha : 1 ≤ α) (ht : 1 ≤ t) {r : ℕ} (hrt : r ≤ 20*t)
    (hl : (D.longest : ℝ) ≤ A*(r:ℝ)^α) {s : ℕ} (hs : s ≤ 8*t) :
    ((D.expand s).longest : ℝ) ≤ (A*20^α+16)*(t:ℝ)^α := by
  rw [longest_expand]
  push_cast
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hr' : (r : ℝ) ≤ 20*t := by exact_mod_cast hrt
  have hs' : (s : ℝ) ≤ 8*t := by exact_mod_cast hs
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg r) hr' (by linarith : 0 ≤ α)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 20) (Nat.cast_nonneg t)] at hpow
  have hone := Real.rpow_le_rpow_of_exponent_le ht' ha
  rw [Real.rpow_one] at hone
  nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ A)]

private theorem expand_valid {w s : ℕ} {D : Rectangle w}
    (hD : D.valid) (hw : D.longest + 2*s ≤ w) : (D.expand s).valid := by
  obtain ⟨h₁,h₂,_⟩ := hD
  exact ⟨by simp [Rectangle.expand]; omega, by simp [Rectangle.expand]; omega,
    longest_expand D s ▸ hw⟩

private def box {w : ℕ} (D : Rectangle w) (t i : ℕ) := (D.expand (i*t)).sites

private def inner {w : ℕ} (D : Rectangle w) (t : ℕ) := box D t 4 \ box D t 2

private def outer {w : ℕ} (D : Rectangle w) (t : ℕ) := box D t 8 \ box D t 6

private theorem box_mono {w t i j : ℕ} (D : Rectangle w) (hij : i ≤ j) :
    box D t i ⊆ box D t j := expand_mono D (Nat.mul_le_mul_right t hij)

private theorem box_sep {w t i j : ℕ} (D : Rectangle w) (hij : i+1 ≤ j)
    {x y : Site w w} (hx : x ∈ box D t i) (hy : y ∉ box D t j) :
    t ≤ siteDist x y := by
  apply expand_separated D (i*t) t hx
  intro h
  exact hy (expand_mono D (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right t hij) h)

private theorem interaction_comm {w : ℕ} (C c : ℝ) (P Q : Finset (Site w w)) :
    interaction C c P Q = interaction C c Q P := by
  unfold interaction
  congr 1
  rw [Finset.sum_comm]
  simp only [fun x y : Site w w => Bg.PathGeometry.dist_comm x y]

private theorem boundary_card_le {w : ℕ} (B : Finset (Site w w)) :
    (boundary B).card ≤ B.card :=
  Finset.card_le_card (by classical exact Finset.filter_subset _ _)

private theorem two_ring_errors {X : Type} [MeasurableSpace X]
    {v : VertexLaw X} {C c b d : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hv : v.increments C c)
    (hf : DensityFacts v C)
    (hbd : ∀ P Q : v.Sites, Disjoint P Q → ∀ t : ℕ,
      (∀ x ∈ P, ∀ y ∈ Q, t ≤ siteDist x y) →
      interaction C c P Q ≤ b*(boundary P).card*Real.exp (-d*t))
    (hb : 0 < b) (D : Rectangle v.w) {t : ℕ} {S T : v.Sites}
    (hS : S ⊆ D.sites) (hT : Disjoint T (D.expand (8*t)).sites)
    {L : ℝ} (hsize : ∀ s ≤ 8*t, ((D.expand s).longest : ℝ) ≤ L) :
    let P := inner D t
    let Q := outer D t
    let e := 2*b*L^2*Real.exp (-d*t)
    Disjoint (S ∪ T) (P ∪ Q) ∧
    (∀ a, |Real.log (v.conditionalDensity S (P ∪ Q ∪ T) a /
      v.conditionalDensity S P a)| ≤ e) ∧
    (∀ a, |Real.log (v.conditionalDensity T (P ∪ Q) a /
      v.conditionalDensity T Q a)| ≤ e) := by
  let P := inner D t
  let Q := outer D t
  let e := 2*b*L^2*Real.exp (-d*t)
  have hs₂ : S ⊆ box D t 2 := hS.trans (by simpa [box, expand_zero] using
    (box_mono (t := t) D (show 0 ≤ 2 by decide)))
  have hn₂₄ : box D t 2 ⊆ box D t 4 := box_mono D (by decide)
  have hn₄₆ : box D t 4 ⊆ box D t 6 := box_mono D (by decide)
  have hn₆₈ : box D t 6 ⊆ box D t 8 := box_mono D (by decide)
  change Disjoint T (box D t 8) at hT
  have hT₈ : T ⊆ Finset.univ \ box D t 8 :=
    fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hT hx⟩
  have hcap (i : ℕ) (hi : i ≤ 8) : ((boundary (box D t i)).card : ℝ) ≤ L^2 := by
    have hcard := (boundary_card_le (box D t i)).trans (card_expand_le D (i*t))
    have hcard' : ((boundary (box D t i)).card : ℝ) ≤ ((D.longest : ℝ)+2*(i*t))^2 := by
      exact_mod_cast hcard
    have hs := hsize (i*t) (Nat.mul_le_mul_right t hi)
    rw [longest_expand] at hs
    push_cast at hs
    exact hcard'.trans (pow_le_pow_left₀ (by positivity) hs _)
  have hU₁ : P ∪ (Finset.univ \ box D t 4) = Finset.univ \ box D t 2 := by
    ext x
    simp only [P, inner, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hx : x ∈ box D t 2
    · simp [hx, hn₂₄ hx]
    · simp [hx, em]
  have hU₂ : Q ∪ box D t 6 = box D t 8 := Finset.sdiff_union_of_subset hn₆₈
  have hint₁ := hbd (box D t 2) (Finset.univ \ box D t 4)
    (Finset.disjoint_sdiff.mono_left hn₂₄) t (fun x hx y hy =>
      box_sep D (by decide : 2+1 ≤ 4) hx (Finset.mem_sdiff.mp hy).2)
  have hint₂ := hbd (box D t 6) (Finset.univ \ box D t 8)
    (Finset.disjoint_sdiff.mono_left hn₆₈) t (fun x hx y hy =>
      box_sep D (by decide : 6+1 ≤ 8) hx (Finset.mem_sdiff.mp hy).2)
  have hc₁ : 2 * interaction C c (box D t 2) (Finset.univ \ box D t 4) ≤ e := by
    unfold e
    nlinarith [mul_le_mul_of_nonneg_right (hcap 2 (by decide))
      (mul_nonneg hb.le (Real.exp_pos (-d*t)).le)]
  have hc₂ : 2 * interaction C c (Finset.univ \ box D t 8) (box D t 6) ≤ e := by
    rw [interaction_comm]
    unfold e
    nlinarith [mul_le_mul_of_nonneg_right (hcap 6 (by decide))
      (mul_nonneg hb.le (Real.exp_pos (-d*t)).le)]
  have hP : P ⊆ box D t 4 := Finset.sdiff_subset
  have hQ : Q ⊆ box D t 8 := Finset.sdiff_subset
  have hQ₄ : Disjoint Q (box D t 4) := Finset.disjoint_sdiff.symm.mono_right hn₄₆
  have hP₂ : Disjoint P (box D t 2) := Finset.disjoint_sdiff.symm
  have hSTPQ : Disjoint (S ∪ T) (P ∪ Q) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hP₂.symm.mono_left hs₂, hQ₄.symm.mono_left (hs₂.trans hn₂₄)⟩,
      ⟨hT.mono_right (hP.trans (hn₄₆.trans hn₆₈)), hT.mono_right hQ⟩⟩
  refine ⟨hSTPQ, ?_, ?_⟩
  · intro a
    have he : Q ∪ T ⊆ Finset.univ \ box D t 4 := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.disjoint_left.mp hQ₄ hx
      · exact fun hn => (Finset.mem_sdiff.mp (hT₈ hx)).2 (hn₆₈ (hn₄₆ hn))
    have h₁ : Disjoint P (Finset.univ \ box D t 4) := Finset.disjoint_sdiff.mono_left hP
    have h₂ : Disjoint S (P ∪ (Finset.univ \ box D t 4)) :=
      hU₁ ▸ Finset.disjoint_sdiff.mono_left hs₂
    have hg := hf.drop_prescriptions GapDirectInfluence.proof hC hc hv S P
      (Finset.univ \ box D t 4) (Q ∪ T) h₁ h₂ he a
    rw [hU₁, show Finset.univ \ (Finset.univ \ box D t 2) = box D t 2 by
      ext x
      simp] at hg
    exact Finset.union_assoc P Q T ▸ hg.trans hc₁
  · intro a
    have hg := hf.drop_prescriptions GapDirectInfluence.proof hC hc hv T Q
      (box D t 6) P Finset.disjoint_sdiff.symm (hU₂.symm ▸ hT) (hP.trans hn₄₆) a
    rw [hU₂, Finset.union_comm Q P] at hg
    exact hg.trans hc₂

private theorem small_radius {X : Type} [MeasurableSpace X] {v : VertexLaw X}
    {C A α M : ℝ} (hf : DensityFacts v C) (hC : 0 < C)
    (hA : 1 ≤ A) (ha : 1 ≤ α) (hM : 1 ≤ M)
    {r R : ℕ} (hr : 1 ≤ r) (hR : r ≤ R) (D : Rectangle v.w)
    (hl : (D.longest : ℝ) ≤ A*(r:ℝ)^α)
    {S T : v.Sites} (hS : S ⊆ D.sites) (hST : Disjoint S T) (q : v.Array) :
    |v.logRatio S T q| ≤ (2*C*(A*(R:ℝ)^α)^2*(R:ℝ)^M) * (r:ℝ)^(-M) := by
  have hcard₀ : D.sites.card ≤ D.longest^2 := by
    simpa [expand_zero] using card_expand_le D 0
  have hcard := (Finset.card_le_card hS).trans hcard₀
  have hc : (S.card : ℝ) ≤ (D.longest : ℝ)^2 := by exact_mod_cast hcard
  have hpow (p : ℝ) (hp : 0 ≤ p) : (r:ℝ)^p ≤ (R:ℝ)^p :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hR) hp
  have hs := hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (hl.trans (mul_le_mul_of_nonneg_left (hpow α (by linarith)) (by linarith))) 2)
  have hrp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have he : 1 ≤ (R:ℝ)^M * (r:ℝ)^(-M) := by
    rw [Real.rpow_neg hrp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hrp M), one_mul]
    exact hpow M (by linarith)
  calc
    _ ≤ 2*C*S.card := hf.abs_ratio_le S T hST q
    _ ≤ 2*C*(A*(R:ℝ)^α)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      rw [mul_assoc (2*C*(A*(R:ℝ)^α)^2)]
      exact le_mul_of_one_le_right (by positivity) he

private theorem rescale_radius {t r : ℕ} (hr : 0 < r) (hrt : r ≤ 20*t)
    {M : ℝ} (hM : 1 ≤ M) : 4*(t:ℝ)^(-M) ≤ (4*20^M)*(r:ℝ)^(-M) := by
  have he := Real.rpow_le_rpow_of_nonpos (show 0 < (r : ℝ) by positivity)
    (show (r:ℝ) ≤ 20*t by exact_mod_cast hrt) (show -M ≤ 0 by linarith)
  have hpow : (20:ℝ)^M * (20:ℝ)^(-M) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 20), add_neg_cancel, Real.rpow_zero]
  calc
    _ = (4*20^M)*((20*(t:ℝ))^(-M)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 20) (Nat.cast_nonneg t),
        ← mul_assoc, mul_assoc (4:ℝ), hpow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

end GapRatioUpgrade

open GapRatioUpgrade in
/-- Two separated annuli upgrade the polynomial ratio to any inverse power. -/
theorem GapRatioUpgrade.proof : GapRatioUpgrade.Stmt := by
  intro X _ _ F hF tv α hα poly A M hA hM
  obtain ⟨C,c,hC,hc,hF⟩ := hF
  obtain ⟨b,d,hb,hd,hboundary⟩ := GapBoundarySum.proof C c hC hc
  let K := A*20^α+16
  have hK : 1 ≤ K := by
    have hx : 0 ≤ A*(20:ℝ)^α := by positivity
    dsimp [K]
    linarith
  obtain ⟨B,p,hB,hp,polynomial⟩ := poly K hK
  obtain ⟨V,hV,variation⟩ := tv K α (M+2*p+1) hK hα (by linarith)
  obtain ⟨z,hz⟩ := eventually_atTop.mp
    (polynomial_exp_eventually (K := 2*b*K^2) (by positivity) hd (2*α) M)
  obtain ⟨N,hN⟩ := exists_nat_ge (max z (4*B^2*V))
  let r₀ : ℕ := 10*(N+1)
  let small := 2*C*(A*(r₀:ℝ)^α)^2*(r₀:ℝ)^M
  refine ⟨small+4*20^M, by dsimp [small]; positivity, ?_⟩
  intro j r hr D hD hw hl S T hS hT q
  obtain ⟨hw₀,hv,_⟩ := hF j
  have hf := densityFacts GapConditionalDensity.proof hC hc hv
  have : IsProbabilityMeasure (F j).law := hf.law_prob
  have hST : Disjoint S T := hT.symm.mono_left
    (hS.trans (by simpa [expand_zero] using expand_mono D (Nat.zero_le r)))
  by_cases hsmall : r < r₀
  · exact (small_radius hf hC hA hα hM hr hsmall.le D hl hS hST q).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let t := r/10
  have ht : 1 ≤ t := by dsimp [t]; dsimp [r₀] at hsmall; omega
  have hNt : N ≤ t := by dsimp [t]; dsimp [r₀] at hsmall; omega
  have hrt : r ≤ 20*t := by dsimp [t] at ht ⊢; omega
  have htr : 10*t ≤ r := by dsimp [t]; omega
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hNt' : (N : ℝ) ≤ t := by exact_mod_cast hNt
  have ht₀ : 0 < (t : ℝ) := by linarith
  have hsize (s : ℕ) (hs : s ≤ 8*t) := longest_scale D hA hα ht hrt hl hs
  have hwindow (s : ℕ) (hs : s ≤ 8*t) : (D.expand s).longest + 4*t ≤ (F j).w := by
    rw [longest_expand]
    omega
  have hvalid (s : ℕ) (hs : s ≤ 8*t) : (D.expand s).valid :=
    expand_valid hD (by have := hwindow s hs; rw [longest_expand] at this; omega)
  have hT8 : Disjoint T (D.expand (8*t)).sites := hT.mono_right (expand_mono D (by omega))
  obtain ⟨hSY,h₁,h₂⟩ := two_ring_errors hC hc hv hf (hboundary _ hw₀) hb D hS hT8 hsize
  let P := inner D t
  let Q := outer D t
  have hSP : Disjoint S P := hSY.mono Finset.subset_union_left Finset.subset_union_left
  have hTQ : Disjoint T Q := hSY.mono Finset.subset_union_right Finset.subset_union_right
  have hpBound (z : P → X) : ringTest S P q z ≤ B*(t:ℝ)^p := by
    rw [ringTest_eq_exp hf hSP]
    have hsep : Disjoint P (D.expand t).sites :=
      Finset.disjoint_sdiff.symm.mono_right (expand_mono D (by omega))
    exact polynomial j t ht D hD (by omega)
      (by simpa [expand_zero] using hsize 0 (Nat.zero_le _)) S P hS hsep _
  have hqBound (z : Q → X) : ringTest T Q q z ≤ B*(t:ℝ)^p := by
    rw [ringTest_eq_exp hf hTQ, ratio_symm]
    have hsep : Disjoint T ((D.expand (8*t)).expand t).sites := by
      rw [expand_expand]
      exact hT.mono_right (expand_mono D (by omega))
    exact polynomial j t ht (D.expand (8*t)) (hvalid _ le_rfl) (hwindow _ le_rfl)
      (hsize _ le_rfl) Q T Finset.sdiff_subset hsep _
  have htv : jointTV (F j).law P Q ≤ ENNReal.ofReal (V*(t:ℝ)^(-(M+2*p+1))) := by
    have hs : 4*t ≤ 8*t := by omega
    refine (jointTV_mono (F j).law (U := (D.expand (4*t)).sites)
      (V := Finset.univ \ ((D.expand (4*t)).expand t).sites) Finset.sdiff_subset ?_).trans
      (variation j t ht (D.expand (4*t)) (hvalid _ hs) (hwindow _ hs) (hsize _ hs))
    intro x hx
    rw [expand_expand]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hn =>
      (Finset.mem_sdiff.mp hx).2 (expand_mono D (by omega) hn)⟩
  obtain ⟨m,hm,hm₁,hm₂⟩ := test_product_approx hf hSP hTQ hSY q
    (by positivity) (by positivity) (by positivity) hpBound hqBound htv h₁ h₂
  have hmerr := hm.trans (product_error ht₀ ((le_max_right _ _).trans (hN.trans hNt')))
  have hd₁ : (t:ℝ)^(-M) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht' (by linarith)
  have he : 2*b*(K*(t:ℝ)^α)^2*Real.exp (-d*t) ≤ (t:ℝ)^(-M) := by
    have hpow : ((t:ℝ)^α)^2 = (t:ℝ)^(2*α) := by
      rw [pow_two, ← Real.rpow_add ht₀, two_mul]
    rw [mul_pow, hpow, ← mul_assoc]
    exact hz t ((le_max_left _ _).trans (hN.trans hNt'))
  have hlog := log_from_product (by linarith : (t:ℝ)^(-M)/4 ≤ 1/2) hmerr hm₁ hm₂
  have hlarge : |(F j).logRatio S T q| ≤ 4*(t:ℝ)^(-M) := by
    linarith [Real.rpow_nonneg (Nat.cast_nonneg t) (-M)]
  exact (hlarge.trans (rescale_radius (by omega) hrt hM)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by dsimp [small]; positivity))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end SigmaModel
