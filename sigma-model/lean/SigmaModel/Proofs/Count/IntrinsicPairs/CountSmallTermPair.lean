module

public import SigmaModel.Statements.Count.Intrinsic
public import SigmaModel.Proofs.Count.IntrinsicPairs.Affine
public import SigmaModel.Proofs.Drift.FiniteSide.Smooth
public import SigmaModel.Proofs.Drift.FiniteSide.Support
public import SigmaModel.Proofs.Drift.FiniteSide.PairTest
public import SigmaModel.Proofs.Step.FoldTerm.Projection

/-! # `CountSmallTermPair` (L6913–L6919)

The finite-side small-term test of Drift with quarter turns as spatial symmetries.

-/

public section

namespace SigmaModel.CountIntrinsicPairs

open Classical DriftFiniteSide

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

omit [Fintype G] in
private theorem lifted_affine_angles_turn {T : Periods G} {w u s δ κ : ℝ} {M : ℕ}
    {sym : Finset (Bool × Bool × Bool)}
    {D : BulkPart ℝ n} {F : TermFamily ℝ n G} {K : WeightFamily ℝ n G}
    (hs : turnCodes ⊆ sym) (hD : D.IsRegular sym 8 M u s δ κ) (hA : D.Agrees T w F K)
    (hw : 4 ≤ w) (hT : T.Long w) (hM : 1 ≤ M)
    {Q : Finset Lattice} (hQ : IsSmallSet w Q) {Y : Finset (EdgeOf Lattice)}
    (hY : Periods.plane.sites Y ⊆ Q) {o : Lattice} (ho : o ∈ Q)
    {e v : Amb n} (h : IsFrame e v) (μ : Fin 2) :
    ∃ a : G → ℝ, (∀ x ∈ Q, a (T.proj x) = (x μ - o μ : ℤ)) ∧
      iteratedDeriv 2 (fun t : ℝ =>
        termAngles (F (T.proj o) (Q.image T.proj) (Y.image T.projEdge)) h (t • a)) 0 = 0 := by
  have hpre (x : G) (hx : x ∈ Q.image T.proj) : ∃ y ∈ Q, T.proj y = x :=
    Finset.mem_image.mp hx
  choose l hl hproj using hpre
  let a (x : G) : ℝ := if hx : x ∈ Q.image T.proj then (l x hx μ - o μ : ℤ) else 0
  have hinj := (SmallSupport.proof G T w M hM hT hw).2.1 Q hQ
  have ha (x : Lattice) (hx : x ∈ Q) : a (T.proj x) = (x μ - o μ : ℤ) := by
    have hp := Finset.mem_image_of_mem T.proj hx
    dsimp only [a]
    rw [dite_eq_left hp, hinj (hl _ hp) hx (hproj _ hp)]
  refine ⟨a, ha, ?_⟩
  have he (t : ℝ) :
      termAngles (F (T.proj o) (Q.image T.proj) (Y.image T.projEdge)) h (t • a) =
      D.smooth o Q Y (fun x => tilt h (t * (x μ - o μ : ℤ))) := by
    rw [termAngles, (hA Q Y hQ hY _).1 o ho]
    apply hD.smooth.isLocal o Q Y
    intro x hx
    show tilt h ((t • a) (T.proj x)) = _
    rw [Pi.smul_apply, smul_eq_mul, ha x (hY hx)]
  simp only [he, affine_axis_turn (hs (by decide)) hD o Q Y h μ]

private theorem small_term_pair_test_turn {T : Periods G} {M : ℕ} {w u δ κ : ℝ}
    {sym : Finset (Bool × Bool × Bool)}
    (hw : 4 ≤ w) (hT : T.Long w) (hM : 1 ≤ M) (hu : 0 < u)
    {D : BulkPart ℝ n} {F : TermFamily ℝ n G} {K : WeightFamily ℝ n G}
    (hs : turnCodes ⊆ sym) (hD : D.IsRegular sym 8 M u 64 δ κ)
    (hF : F.IsRegular T 8 M u 64 δ) (hA : D.Agrees T w F K)
    {Q : Finset Lattice} (hQ : IsSmallSet w Q) {Y : Finset (EdgeOf Lattice)}
    (hY : Periods.plane.sites Y ⊆ Q) {o : Lattice} (ho : o ∈ Q)
    (d2 : G → ℝ) (hd : ∀ x ∈ Q, ∀ y ∈ Q, d2 (T.proj y - T.proj x) = euclNorm (y - x) ^ 2)
    {e v : Amb n} (h : IsFrame e v) :
    let P := Q.image T.proj
    let f := termAngles (F (T.proj o) P (Y.image T.projEdge)) h
    ∑ x ∈ P, ∑ y ∈ P, d2 (y - x) * angleHessian f (Pi.single x 1) (Pi.single y 1) = 0 := by
  intro P f
  have hi := (SmallSupport.proof _ T w M hM hT hw).2.1 Q hQ
  have hmap (g : G → ℝ) :
      (∑ x ∈ Q, g (T.proj x)) = ∑ y ∈ P, g y :=
    (Finset.sum_image (fun _ hx _ hy he => hi hx hy he)).symm
  have hf : ContDiffAt ℝ 2 f 0 :=
    (termAngles_smooth hF hu (T.proj o) P (Y.image T.projEdge) h).of_le (by norm_num)
  let J (x y : G) := angleHessian f (Pi.single x 1) (Pi.single y 1)
  have hsym (x y : G) : J x y = J y x := angleHessian_swap hf _ _
  have hsites : T.sites (Y.image T.projEdge) ⊆ P := by
    rw [T.sites_projEdge]
    exact Finset.image_subset_image hY
  have hout (x y : G) (hy : y ∉ P) : J x y = 0 :=
    angleHessian_eq_zero_of_shift hf (termAngles_shift_outside hF (T.proj o) P _
      y (fun hy' => hy (hsites hy')) h)
  have hrow (x : G) : ∑ y ∈ P, J x y = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ P) (fun y _ hy => hout x y hy)]
    exact hessian_sum_row hf (termAngles_shift hF _ _ _ h) x
  have hax (μ : Fin 2) :
      ∑ x ∈ Q, ∑ y ∈ Q, ((y μ : ℝ) - x μ) ^ 2 * J (T.proj x) (T.proj y) = 0 := by
    obtain ⟨a, ha, haa⟩ := lifted_affine_angles_turn hs hD hA hw hT hM hQ hY ho h μ
    have htest : angleHessian f a a = 0 := by
      rw [← iteratedDeriv_line_eq_angleHessian hf]
      exact haa
    rw [hessian_expand_support _ _ P (fun x y hxy =>
      hxy.elim (fun hx => (hsym x y).trans (hout y x hx)) (hout x y))] at htest
    have he : ∑ x ∈ Q, ∑ y ∈ Q,
        a (T.proj x) * a (T.proj y) * J (T.proj x) (T.proj y) = 0 := by
      calc
        _ = ∑ x ∈ P, ∑ y ∈ Q, a x * a (T.proj y) * J x (T.proj y) := hmap _
        _ = ∑ x ∈ P, ∑ y ∈ P, a x * a y * J x y :=
          Finset.sum_congr rfl fun x _ => hmap (fun y => a x * a y * J x y)
        _ = 0 := htest
    have hdiff (x : Lattice) (hx : x ∈ Q) (y : Lattice) (hy : y ∈ Q) :
        (y μ : ℝ) - x μ = a (T.proj y) - a (T.proj x) := by
      rw [ha x hx, ha y hy]
      push_cast
      ring
    calc
      _ = ∑ x ∈ Q, ∑ y ∈ Q,
          (a (T.proj y) - a (T.proj x)) ^ 2 * J (T.proj x) (T.proj y) :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
          rw [hdiff x hx y hy]
      _ = _ := by
        have htest' := centered_pair_test Q (fun x y => J (T.proj x) (T.proj y)) (a ∘ T.proj)
          (fun x _ y _ => hsym _ _) (fun x _ =>
            (hmap (J (T.proj x))).trans (hrow _))
        simpa only [Function.comp_apply, he, mul_zero] using htest'
  change ∑ x ∈ P, ∑ y ∈ P, d2 (y - x) * J x y = 0
  simp_rw [← hmap]
  have hh (x : Lattice) (hx : x ∈ Q) (y : Lattice) (hy : y ∈ Q) :
      d2 (T.proj y - T.proj x) = ((y 0 : ℝ) - x 0) ^ 2 + ((y 1 : ℝ) - x 1) ^ 2 := by
    rw [hd x hx y hy, euclNorm, Real.sq_sqrt (by positivity)]
    simp only [Pi.sub_apply, Int.cast_sub]
  calc
    _ = ∑ x ∈ Q, ∑ y ∈ Q,
        (((y 0 : ℝ) - x 0) ^ 2 + ((y 1 : ℝ) - x 1) ^ 2) * J (T.proj x) (T.proj y) :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hh x hx y hy]
    _ = _ := by simp only [add_mul, Finset.sum_add_distrib, hax 0, hax 1, add_zero]

private theorem small_term_pair_test_univ_turn {T : Periods G} {M : ℕ} {w u δ κ : ℝ}
    {sym : Finset (Bool × Bool × Bool)}
    (hw : 4 ≤ w) (hT : T.Long w) (hM : 1 ≤ M) (hu : 0 < u)
    {D : BulkPart ℝ n} {F : TermFamily ℝ n G} {K : WeightFamily ℝ n G}
    (hs : turnCodes ⊆ sym) (hD : D.IsRegular sym 8 M u 64 δ κ)
    (hF : F.IsRegular T 8 M u 64 δ) (hA : D.Agrees T w F K)
    {P : Finset G} {Q : Finset Lattice} (hQ : IsSmallSet w Q) (hP : Q.image T.proj = P)
    (o : G) (X : Finset (EdgeOf G)) (d2 : G → ℝ)
    (hd : ∀ x ∈ Q, ∀ y ∈ Q, d2 (T.proj y - T.proj x) = euclNorm (y - x) ^ 2)
    {e v : Amb n} (h : IsFrame e v) :
    ∑ x : G, ∑ y : G, d2 (y - x) *
      angleHessian (termAngles (F o P X) h) (Pi.single x 1) (Pi.single y 1) = 0 := by
  by_cases hzero : F o P X = 0
  · have hh : termAngles (F o P X) h = (fun _ : G → ℝ => 0) := by
      rw [hzero]
      rfl
    simp [hh, angleHessian]
  have ⟨ho, hX, _⟩ := hF.supp o P X hzero
  obtain ⟨o', ho', hproj⟩ := Finset.mem_image.mp (hP.symm ▸ hX ho)
  obtain ⟨Y, hY, hi⟩ := smallSupport_lift_graph hw hT hQ hP hX
  have hc := small_term_pair_test_turn hw hT hM hu hs hD hF hA hQ hY ho' d2 hd h
  dsimp only at hc
  rw [hP, hi, hproj] at hc
  let f := termAngles (F o P X) h
  let J (x y : G) := angleHessian f (Pi.single x 1) (Pi.single y 1)
  have hf : ContDiffAt ℝ 2 f 0 := (termAngles_smooth hF hu o P X h).of_le (by norm_num)
  have hzero' (x y : G) (hy : y ∉ P) : J x y = 0 :=
    angleHessian_eq_zero_of_shift hf
      (termAngles_shift_outside hF o P X y (fun hc => hy (hX hc)) h)
  have hsum : (∑ x ∈ P, ∑ y ∈ P, d2 (y - x) * J x y) =
      ∑ x : G, ∑ y : G, d2 (y - x) * J x y := by
    calc
      _ = ∑ x ∈ P, ∑ y : G, d2 (y - x) * J x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_subset (Finset.subset_univ P) fun y _ hy => by
          rw [hzero' x y hy, mul_zero]
      _ = _ := Finset.sum_subset (Finset.subset_univ P) fun x _ hx =>
        Finset.sum_eq_zero fun y _ => by
          have hz : J x y = 0 := (angleHessian_swap hf _ _).trans (hzero' y x hx)
          rw [hz, mul_zero]
  exact hsum.symm.trans hc

end SigmaModel.CountIntrinsicPairs

namespace SigmaModel

open Classical DriftFiniteSide CountIntrinsicPairs

theorem CountSmallTermPair.proof : CountSmallTermPair.Stmt := by
  intro n G _ _ T M w u δ ω hw hT hM hu D F K sym hs hD hF hA P Q hQ hP o E d2 hd e v h
  have key := small_term_pair_test_univ_turn hw hT hM hu hs hD hF hA hQ hP o E d2 hd h
  have hf : ContDiffAt ℝ 2 (termAngles (F o P E) h) 0 :=
    (termAngles_smooth hF hu o P E h).of_le (by norm_num)
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mixed_deriv_eq_angleHessian hf]
  rfl

end SigmaModel
