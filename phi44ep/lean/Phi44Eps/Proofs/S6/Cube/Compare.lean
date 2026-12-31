module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Proofs.S6.Cube.Tails
public import Phi44Eps.Statements.S6.Cube
import Phi44Eps.Proofs.S5.Comparison.Interaction
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Coupling
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S6.Cube.Face
import Phi44Eps.Proofs.S6.Cube.Volume
import Phi44Eps.Proofs.S6.Monotone.Reflection

/-!
# The comparison with the ferromagnet on a fixed set (paper, Lemma 6.9, Step 2, lines 1617–1624)

`one_le_of_mem`: for a fixed set `𝒮 ⊂ 𝒬_n` that contains `0`,
`1 ≤ χ_R⁻¹ ∑_{x∈𝒮} G̃_𝒮(0,x) + ∑_{x∈𝒮} G̃_𝒮(0,x) (∑_{y∈𝒬_n∖𝒮} J_R(x,y) + 2C ∑_i δ_i(x)^{-3/2})`.
In a finite set `Λ ⊃ 𝒬_n` the law is compared with the one in which the spins in `𝒮` have the matrix (e.bubble.JS) and the other spins are independent.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CubeSet

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {n : ℕ}

/-- `χ_R > 0`. -/
theorem cutChi_pos (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : 0 < cutChi ε g lam R :=
  (runningCouplingPositive ε hε g lam R hgb hR hχ).1

/-- `χ_R` is the sum of the two-point function. -/
theorem hasSum_twoPoint (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    HasSum (fun x => twoPoint (cutLaw ε g lam R 0) x) (cutChi ε g lam R) := by
  have h : cutChi ε g lam R = ∑' x, twoPoint (cutLaw ε g lam R 0) x := by
    rw [cutChi, cutSusceptibility, susceptibility, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun x => ENNReal.toReal_ofReal (twoPoint_cutLaw_nonneg hε hgb hR x)
  rw [h]
  exact (summable_twoPoint hε hgb hR hχ).hasSum

/-- The maximum in (e.bubble.JS) is nonnegative and at most the sum over the faces. -/
private theorem max_bounds (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hR : 0 < R) {x y : Site} (hx : x ∈ cube n) (hy : y ∈ cube n) :
    0 ≤ interactionKernel ε lam (cutKernel ε R) (x - y) - cubeMatrix n (interactionKernel ε lam (cutKernel ε R)) x y ∧
    interactionKernel ε lam (cutKernel ε R) (x - y) - cubeMatrix n (interactionKernel ε lam (cutKernel ε R)) x y ≤
      ∑ i : CubeFace, interactionKernel ε lam (cutKernel ε R) (x - (facePlane n i).reflect y) := by
  have hJ0 := (TwoPointFold.isInteractionKernel_of_isCutoff hε lam (Or.inr ⟨R, hR, rfl⟩ : IsCutoff ε (cutKernel ε R))).2.1
  have hi (i : CubeFace) : 0 ≤ interactionKernel ε lam (cutKernel ε R) (x - (facePlane n i).reflect y) := by
    refine hJ0 _ fun e => ?_
    have h1 := one_le_faceDist hx i
    rw [sub_eq_zero.1 e, faceDist_reflect] at h1
    have h2 := one_le_faceDist hy i
    omega
  simp only [cubeMatrix, sub_sub_cancel]
  exact ⟨(hi (0, 1)).trans (le_sup' (fun i : CubeFace => interactionKernel ε lam (cutKernel ε R) (x - (facePlane n i).reflect y)) (mem_univ (0, 1))),
    sup'_le _ _ fun i _ => single_le_sum (fun i _ => hi i) (mem_univ i)⟩

/-- The couplings that are removed at the site `u ∈ 𝒮`, summed over a set `Λ` (line 1623). -/
private theorem removed_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) {C : ℝ} (hT : HasTail (interactionKernel ε lam (cutKernel ε R)) C) {S Λ : Finset Site}
    (hS : S ⊆ cube n) (hΛ : cube n ⊆ Λ) {u : Site} (hu : u ∈ S) :
    ∑ v ∈ Λ, (if v ∈ S then interactionKernel ε lam (cutKernel ε R) (u - v) - cubeMatrix n (interactionKernel ε lam (cutKernel ε R)) u v
        else interactionKernel ε lam (cutKernel ε R) (u - v)) ≤
      ∑ v ∈ cube n \ S, interactionKernel ε lam (cutKernel ε R) (u - v) + 2 * C * ∑ i : CubeFace, (faceDist n i u : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hJ0 := (TwoPointFold.isInteractionKernel_of_isCutoff hε lam (Or.inr ⟨R, hR, rfl⟩ : IsCutoff ε (cutKernel ε R))).2.1
  have huc := hS hu
  have hinj : Function.Injective fun v : Site => u - v := fun v v' e => sub_right_injective e
  rw [← sum_sdiff hΛ, ← sum_sdiff hS]
  have e1 : ∑ v ∈ S, (if v ∈ S then interactionKernel ε lam (cutKernel ε R) (u - v) - cubeMatrix n (interactionKernel ε lam (cutKernel ε R)) u v
      else interactionKernel ε lam (cutKernel ε R) (u - v)) ≤ C * ∑ i : CubeFace, (faceDist n i u : ℝ) ^ (-(3 / 2) : ℝ) := by
    refine (sum_le_sum fun v hv => (ite_eq_left hv).trans_le (max_bounds hε lam hR huc (hS hv)).2).trans ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun i _ => hT.sum_le (f := fun v => u - (facePlane n i).reflect v) (fun v _ v' _ e => ?_) (one_le_faceDist huc i) fun v hv => ⟨i.1, ?_⟩
    · rw [← (facePlane n i).reflect_reflect v, sub_right_injective e, LatticePlane.reflect_reflect]
    · have h1 := faceDist_sub_le n i u ((facePlane n i).reflect v)
      have h2 := one_le_faceDist (hS hv) i
      rw [faceDist_reflect] at h1
      omega
  have e2 : ∑ v ∈ cube n \ S, (if v ∈ S then interactionKernel ε lam (cutKernel ε R) (u - v) - cubeMatrix n (interactionKernel ε lam (cutKernel ε R)) u v
      else interactionKernel ε lam (cutKernel ε R) (u - v)) = ∑ v ∈ cube n \ S, interactionKernel ε lam (cutKernel ε R) (u - v) :=
    sum_congr rfl fun v hv => ite_eq_right (mem_sdiff.1 hv).2
  have e3 : ∑ v ∈ Λ \ cube n, (if v ∈ S then interactionKernel ε lam (cutKernel ε R) (u - v) - cubeMatrix n (interactionKernel ε lam (cutKernel ε R)) u v
      else interactionKernel ε lam (cutKernel ε R) (u - v)) ≤ C * ∑ i : CubeFace, (faceDist n i u : ℝ) ^ (-(3 / 2) : ℝ) := by
    have hface (v : Site) (hv : v ∈ Λ \ cube n) : ∃ i : CubeFace, faceDist n i v ≤ 0 := by
      obtain ⟨k, hk⟩ := not_forall.1 fun h => (mem_sdiff.1 hv).2 (mem_cube.2 h)
      rcases le_abs.1 (not_lt.1 hk) with h | h
      · exact ⟨(k, 1), by simp only [faceDist, Units.val_one]; omega⟩
      · exact ⟨(k, -1), by simp only [faceDist, Units.val_neg, Units.val_one]; omega⟩
    have hvu {v : Site} (hv : v ∈ Λ \ cube n) : u - v ≠ 0 := fun e => (mem_sdiff.1 hv).2 (sub_eq_zero.1 e ▸ huc)
    calc _ ≤ ∑ v ∈ Λ \ cube n, ∑ i : CubeFace, if faceDist n i v ≤ 0 then interactionKernel ε lam (cutKernel ε R) (u - v) else 0 := by
          refine sum_le_sum fun v hv => ?_
          rw [ite_eq_right fun h => (mem_sdiff.1 hv).2 (hS h)]
          obtain ⟨i, hi⟩ := hface v hv
          exact (ite_eq_left hi).ge.trans (single_le_sum (f := fun i : CubeFace => if faceDist n i v ≤ 0 then interactionKernel ε lam (cutKernel ε R) (u - v) else 0)
            (fun i _ => by split_ifs; exacts [hJ0 _ (hvu hv), le_rfl]) (mem_univ i))
      _ ≤ _ := by
          rw [sum_comm, mul_sum]
          refine sum_le_sum fun i _ => ?_
          rw [← sum_filter]
          refine hT.sum_le hinj.injOn (one_le_faceDist huc i) fun v hv => ⟨i.1, ?_⟩
          have h1 := faceDist_sub_le n i u v
          have h2 := (mem_filter.1 hv).2
          omega
  rw [e2]
  linarith

/-- The comparison in a finite set `Λ`, summed over the second point. -/
private theorem finite_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {C : ℝ}
    (hT : HasTail (interactionKernel ε lam (cutKernel ε R)) C) {S Λ : Finset Site} (hS : S ⊆ cube n) (hΛ : cube n ⊆ Λ) (h0 : 0 ∈ S) :
    ∑ y ∈ Λ, pairMoment (boxLaw g (-lam) (interactionKernel ε lam (cutKernel ε R)) Λ 0) 0 y ≤ ∑ x ∈ S, cubeTwoPoint ε g lam R n S 0 x +
      ∑ x ∈ S, cubeTwoPoint ε g lam R n S 0 x *
        (∑ y ∈ cube n \ S, interactionKernel ε lam (cutKernel ε R) (x - y) + 2 * C * ∑ i : CubeFace, (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ)) * cutChi ε g lam R := by
  classical
  have hD : IsCutoff ε (cutKernel ε R) := Or.inr ⟨R, hR, rfl⟩
  have hJ := TwoPointFold.isInteractionKernel_of_isCutoff hε lam hD
  set J := interactionKernel ε lam (cutKernel ε R) with hJdef
  have hSΛ : S ⊆ Λ := hS.trans hΛ
  have hcubeF := isFerromagnetic_cubeMatrix hε lam hR hS
  have hF := isFerromagnetic_kernelMatrix hJ Λ
  -- the matrix of the ferromagnet with independent spins outside `S`
  let K : Matrix Λ Λ ℝ := fun u v => if (u : Site) ∈ S ∧ (v : Site) ∈ S then cubeMatrix n J u v else if u = v then J (u.1 - v.1) else 0
  have hKS {u v : Λ} (hu : u.1 ∈ S) (hv : v.1 ∈ S) : K u v = cubeMatrix n J u v := ite_eq_left ⟨hu, hv⟩
  have hK0 {u v : Λ} (h : ¬(u.1 ∈ S ∧ v.1 ∈ S)) (huv : u ≠ v) : K u v = 0 := (ite_eq_right h).trans (ite_eq_right huv)
  have hK : IsFerromagnetic K := by
    refine ⟨Matrix.IsSymm.ext fun u v => ?_, fun u v huv => ?_⟩
    · by_cases h : u.1 ∈ S ∧ v.1 ∈ S
      · rw [hKS h.1 h.2, hKS h.2 h.1]
        exact hcubeF.1.apply ⟨u.1, h.1⟩ ⟨v.1, h.2⟩
      · rcases eq_or_ne u v with rfl | huv
        · rfl
        · rw [hK0 h huv, hK0 (fun h' => h h'.symm) huv.symm]
    · by_cases h : u.1 ∈ S ∧ v.1 ∈ S
      · rw [hKS h.1 h.2]
        exact hcubeF.2 ⟨u.1, h.1⟩ ⟨v.1, h.2⟩ fun e => huv (Subtype.ext (congrArg (fun z : S => (z : Site)) e))
      · rw [hK0 h huv]
  have hKle (u v : Λ) : K u v ≤ kernelMatrix J Λ u v := by
    by_cases h : u.1 ∈ S ∧ v.1 ∈ S
    · rw [hKS h.1 h.2]
      exact sub_nonneg.1 (max_bounds hε lam hR (hS h.1) (hS h.2)).1
    · rcases eq_or_ne u v with rfl | huv
      · simp only [K, ite_eq_right h, ite_true, kernelMatrix, le_refl]
      · rw [hK0 h huv]
        exact hF.2 u v huv
  -- its two-point function
  let o : Λ := ⟨0, hSΛ h0⟩
  have hdec := pairMoment_decoupled (b := -lam) hgb.1 (fun u : Λ => u.1 ∈ S) (J := K) fun u v hu hv =>
    ⟨hK0 (fun h => hv h.2) fun e => hv (e ▸ hu), hK0 (fun h => hv h.1) fun e => hv (e ▸ hu)⟩
  have hG' (u : Λ) (hu : u.1 ∈ S) : pairMoment (ferroLaw g (-lam) K 0) o u = cubeTwoPoint ε g lam R n S 0 u := by
    rw [hdec.1 o u h0 hu, cubeTwoPoint, ferroTwoPointOn_of_mem _ _ _ h0 hu]
    refine le_antisymm ?_ ?_
    · exact pairMoment_embedding_le hgb ⟨Matrix.IsSymm.ext fun a b => hK.1.apply _ _, fun a b h => hK.2 _ _ fun e => h (Subtype.ext e)⟩ hcubeF
        (e := fun a : {u : Λ // u.1 ∈ S} => (⟨a.1.1, a.2⟩ : S)) (fun a b e => Subtype.ext (Subtype.ext (congrArg (fun z : S => (z : Site)) e)))
        (fun a b => (hKS a.2 b.2).le) ⟨o, h0⟩ ⟨u, hu⟩
    · exact pairMoment_embedding_le hgb hcubeF ⟨Matrix.IsSymm.ext fun a b => hK.1.apply _ _, fun a b h => hK.2 _ _ fun e => h (Subtype.ext e)⟩
        (e := fun a : S => (⟨⟨a.1, hSΛ a.2⟩, a.2⟩ : {u : Λ // u.1 ∈ S})) (fun a b e => Subtype.ext (congrArg (fun z : {u : Λ // u.1 ∈ S} => (z.1 : Site)) e))
        (fun a b => (hKS (u := ⟨a.1, hSΛ a.2⟩) (v := ⟨b.1, hSΛ b.2⟩) a.2 b.2).ge) ⟨0, h0⟩ ⟨u, hu⟩
  have hG0 (u : Λ) (hu : u.1 ∉ S) : pairMoment (ferroLaw g (-lam) K 0) o u = 0 := hdec.2 o u h0 hu
  -- the two-point function in `Λ`
  obtain ⟨r, hr⟩ := FreeInequalities.exists_retract (hSΛ h0)
  have hrr (z : Λ) : r z = z := Subtype.ext (hr z z.2)
  have hbox (u v : Λ) : pairMoment (ferroLaw g (-lam) (kernelMatrix J Λ) 0) u v = pairMoment (boxLaw g (-lam) J Λ 0) u v := by
    rw [FreeInequalities.pairMoment_boxLaw g (-lam) _ hr u.2 v.2, hrr, hrr]
  have hrow (v : Λ) : ∑ y : Λ, pairMoment (ferroLaw g (-lam) (kernelMatrix J Λ) 0) v y ≤ cutChi ε g lam R := by
    calc _ ≤ ∑ y : Λ, twoPoint (cutLaw ε g lam R 0) (y.1 - v.1) := sum_le_sum fun y _ => by
          rw [hbox, TwoPointFold.twoPoint_sub hε hgb hD, pairMoment_comm (latticeLaw ε g lam (cutKernel ε R) 0)]
          exact FreeInequalities.pairMoment_boxLaw_le hgb hJ Λ v y
      _ = ∑ w ∈ (univ : Finset Λ).image (fun y : Λ => y.1 - v.1), twoPoint (cutLaw ε g lam R 0) w :=
          (sum_image fun y _ y' _ e => Subtype.ext (sub_left_injective e)).symm
      _ ≤ _ := sum_le_hasSum _ (fun w _ => twoPoint_cutLaw_nonneg hε hgb hR w) (hasSum_twoPoint hε hgb hR hχ)
  -- Lemma 5.2
  have hcomp := (interactionComparison Λ g (-lam) (kernelMatrix J Λ) K hgb hF hK hKle).2.2
  have h1 : ∑ y : Λ, pairMoment (ferroLaw g (-lam) (kernelMatrix J Λ) 0) o y ≤ ∑ y : Λ, pairMoment (ferroLaw g (-lam) K 0) o y +
      ∑ u : Λ, pairMoment (ferroLaw g (-lam) K 0) o u * (∑ v : Λ, (kernelMatrix J Λ u v - K u v)) * cutChi ε g lam R := by
    calc _ ≤ ∑ y : Λ, (pairMoment (ferroLaw g (-lam) K 0) o y +
          ∑ u, ∑ v, pairMoment (ferroLaw g (-lam) K 0) o u * (kernelMatrix J Λ u v - K u v) * pairMoment (ferroLaw g (-lam) (kernelMatrix J Λ) 0) v y) :=
          sum_le_sum fun y _ => by linarith [(hcomp o y).2]
      _ = ∑ y : Λ, pairMoment (ferroLaw g (-lam) K 0) o y + ∑ u, ∑ v, pairMoment (ferroLaw g (-lam) K 0) o u * (kernelMatrix J Λ u v - K u v) *
            ∑ y, pairMoment (ferroLaw g (-lam) (kernelMatrix J Λ) 0) v y := by
          rw [sum_add_distrib, sum_comm]
          refine congrArg _ (sum_congr rfl fun u _ => ?_)
          rw [sum_comm]
          exact sum_congr rfl fun v _ => (mul_sum _ _ _).symm
      _ ≤ _ := by
          refine add_le_add_right (sum_le_sum fun u _ => ?_) _
          rw [mul_sum, sum_mul]
          exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hrow v) (mul_nonneg (pairMoment_nonneg hgb hK _ _) (sub_nonneg.2 (hKle u v)))
  -- back to sums over sites
  have h2 : ∑ y ∈ Λ, pairMoment (boxLaw g (-lam) J Λ 0) 0 y = ∑ y : Λ, pairMoment (ferroLaw g (-lam) (kernelMatrix J Λ) 0) o y := by
    rw [← sum_coe_sort Λ]
    exact sum_congr rfl fun y _ => (hbox o y).symm
  have hsum (f : Λ → ℝ) (f' : Site → ℝ) (hf : ∀ u : Λ, u.1 ∈ S → f u = f' u) (hf0 : ∀ u : Λ, u.1 ∉ S → f u = 0) : ∑ u, f u = ∑ x ∈ S, f' x := by
    calc ∑ u, f u = ∑ u : Λ, if u.1 ∈ S then f' u else 0 := sum_congr rfl fun u _ => by
          split_ifs with h
          exacts [hf u h, hf0 u h]
      _ = ∑ x ∈ Λ, if x ∈ S then f' x else 0 := sum_coe_sort Λ fun x => if x ∈ S then f' x else 0
      _ = ∑ x ∈ S, f' x := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hSΛ]
  rw [h2]
  refine h1.trans (add_le_add (hsum _ _ hG' hG0).le ?_)
  let B (x : Site) : ℝ := ∑ v ∈ Λ, if v ∈ S then J (x - v) - cubeMatrix n J x v else J (x - v)
  rw [hsum _ (fun x => cubeTwoPoint ε g lam R n S 0 x * B x * cutChi ε g lam R) (fun u hu => ?_) fun u hu => by rw [hG0 u hu, zero_mul, zero_mul]]
  · refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (removed_le hε hR hT hS hΛ hx) (cubeTwoPoint_nonneg hε hgb hR hS 0 x))
      (cutChi_pos hε hgb hR hχ).le
  · rw [hG' u hu]
    congr 2
    refine Eq.trans ?_ (sum_coe_sort Λ fun v => if v ∈ S then J (u - v) - cubeMatrix n J u v else J (u - v))
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v.1 ∈ S
    · rw [ite_eq_left hv, hKS hu hv]
      rfl
    · rw [ite_eq_right hv, hK0 (fun h => hv h.2) fun e => hv (e ▸ hu), sub_zero]
      rfl

/-- **Step 2 of the proof of Lemma 6.9**, for a fixed set that contains the origin (line 1620). -/
theorem one_le_of_mem (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {C : ℝ}
    (hT : HasTail (interactionKernel ε lam (cutKernel ε R)) C) {S : Finset Site} (hS : S ⊆ cube n) (h0 : 0 ∈ S) :
    1 ≤ (cutChi ε g lam R)⁻¹ * ∑ x ∈ S, cubeTwoPoint ε g lam R n S 0 x + ∑ x ∈ S, cubeTwoPoint ε g lam R n S 0 x *
      (∑ y ∈ cube n \ S, interactionKernel ε lam (cutKernel ε R) (x - y) + 2 * C * ∑ i : CubeFace, (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ)) := by
  classical
  have hD : IsCutoff ε (cutKernel ε R) := Or.inr ⟨R, hR, rfl⟩
  have hJ := TwoPointFold.isInteractionKernel_of_isCutoff hε lam hD
  have hpos := cutChi_pos hε hgb hR hχ
  set A := ∑ x ∈ S, cubeTwoPoint ε g lam R n S 0 x
  set B := ∑ x ∈ S, cubeTwoPoint ε g lam R n S 0 x *
      (∑ y ∈ cube n \ S, interactionKernel ε lam (cutKernel ε R) (x - y) + 2 * C * ∑ i : CubeFace, (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ)) with hB
  have h1 : cutChi ε g lam R ≤ A + B * cutChi ε g lam R := by
    refine le_of_tendsto (hasSum_twoPoint hε hgb hR hχ) (Eventually.of_forall fun F => ?_)
    refine le_of_tendsto (tendsto_finsetSum F fun x _ => FreeInequalities.tendsto_pairMoment hgb hJ 0 x) ?_
    filter_upwards [eventually_ge_atTop (F ∪ cube n)] with Λ hΛ
    have h2 := finite_le hε hgb hR hχ hT hS (subset_union_right.trans hΛ) h0
    rw [← sum_mul] at h2
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left.trans hΛ) fun x _ _ => ?_) h2
    obtain ⟨r, hr⟩ := FreeInequalities.exists_retract (hΛ (mem_union_right _ (hS h0)))
    rw [FreeInequalities.pairMoment_boxLaw _ _ _ hr (hΛ (mem_union_right _ (hS h0))) ‹x ∈ Λ›]
    exact pairMoment_nonneg hgb (isFerromagnetic_kernelMatrix hJ Λ) _ _
  have h2 : (cutChi ε g lam R)⁻¹ * (A + B * cutChi ε g lam R) = (cutChi ε g lam R)⁻¹ * A + B := by
    field_simp
  rw [← h2, ← inv_mul_cancel₀ hpos.ne']
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpos.le)

end Phi44Eps.Proofs.CubeSet
