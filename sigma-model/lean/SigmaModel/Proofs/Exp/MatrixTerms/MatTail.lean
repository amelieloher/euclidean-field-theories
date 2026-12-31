module

public import SigmaModel.Proofs.Exp.MatrixTerms.Domain
public import SigmaModel.Proofs.Exp.MatrixTerms.SmoothPower
import SigmaModel.Proofs.Exp.CentreChords.AffineLocal
import SigmaModel.Proofs.Exp.SquareNormal.Jets

/-!
# Termwise differentiability of the ordinary tails (L1630–L1634)

The trace and tangent summands reduce to scalar readouts of a matrix power
series. All derivatives are taken on the finite rotation parameter space.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical Filter ObsJets
open scoped Matrix Topology

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem LinkDomain.restrict {P R : Finset G'} {K B Z : ℝ} (h : LinkDomain X s P K B Z)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hR : R ⊆ P) :
    LinkDomain X s R K B Z := by
  let e : X.freeIn s R → X.freeIn s P := fun x => ⟨x, Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp x.property).1,
      (CentreChords.mem_sites_iff X hg hc P x).mpr
        (hR ((CentreChords.mem_sites_iff X hg hc R x).mp
          (Finset.mem_inter.mp x.property).2))⟩⟩
  exact ⟨h.strength, h.small, fun x y => h.precision (e x) (e y),
    fun x y => h.covariance (e x) (e y), h.precision_range, h.covariance_range, h.symmetric,
    fun x y hxy => h.chord (e x) (e y) hxy, fun x => h.coordinate (e x), fun x => h.mean (e x)⟩

private theorem kernel_rows {I : Type} [Fintype I] (M : Matrix I I ℝ)
    {d : I → I → ℝ} {a K : ℝ} (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y)
    (h : Bg.KernelBound d a M K K) (x : I) : ∑ y, |M x y| ≤ K := by
  have hr := (h.1 x).2
  rw [tsum_fintype] at hr
  refine (Finset.sum_le_sum fun y _ => ?_).trans hr
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg ha (hd x y)))

theorem contracted_row_small {R : Finset G'} {K B Z : ℝ} (h : LinkDomain X s R K B Z)
    (hd : ∀ x y, 0 ≤ X.T.dist x y)
    (hA : Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y) K⁻¹ (X.walkA s R) K K)
    (hC : Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y) K⁻¹ (X.walkC s R) K K)
    (hsmall : K ^ 2 * B ^ 2 ≤ 1 / 8) :
    ∀ x, ∑ y, |(X.walkC s R * chordMat (X.walkA s R) (X.walkT s R)) x y| ≤ 1 / 8 := by
  classical
  have hK : 0 ≤ K := h.strength.trans' zero_le_one
  have hB : 0 ≤ B := h.small.1.trans h.small.2.2.1
  let N := chordMat (X.walkA s R) (X.walkT s R)
  have hn (x y : X.freeIn s R) : |N x y| ≤ |X.walkA s R x y| * (B ^ 2 / 2) := by
    by_cases hxy : X.T.dist x y ≤ X.range
    · unfold N chordMat
      rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
        abs_pow, abs_of_nonneg (norm_nonneg _)]
      have he : ‖(X.walkT s R x : Amb n) - X.walkT s R y‖ ≤ B := h.chord x y hxy
      calc
        _ ≤ |X.walkA s R x y| / 2 * B ^ 2 := by gcongr
        _ = _ := by ring
    · have hz := h.precision_range x y (lt_of_not_ge hxy)
      simp [N, chordMat, StepOn.walkA, hz]
  have hN (x : X.freeIn s R) : ∑ y, |N x y| ≤ K * (B ^ 2 / 2) := by
    refine (Finset.sum_le_sum fun y _ => hn x y).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (kernel_rows (X.walkA s R) (inv_nonneg.mpr hK) (fun x y => hd x y) hA x)
      (by positivity)
  intro x
  change (∑ y, |(X.walkC s R * N) x y|) ≤ 1 / 8
  calc
    _ ≤ ∑ y, ∑ z, |X.walkC s R x z| * |N z y| := by
      apply Finset.sum_le_sum
      intro y _
      rw [Matrix.mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ = ∑ z, |X.walkC s R x z| * ∑ y, |N z y| := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ z, |X.walkC s R x z| * (K * (B ^ 2 / 2)) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hN z) (abs_nonneg _)
    _ = (∑ z, |X.walkC s R x z|) * (K * (B ^ 2 / 2)) := by rw [Finset.sum_mul]
    _ ≤ K * (K * (B ^ 2 / 2)) := mul_le_mul_of_nonneg_right
      (kernel_rows (X.walkC s R) (inv_nonneg.mpr hK) (fun x y => hd x y) hC x)
      (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg K, sq_nonneg B]

section Matrix

variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq I] in
private theorem smooth_mul {F G : E → Matrix I I ℝ} {r : ℕ}
    (hF : ∀ i j, ContDiffAt ℝ r (fun v => F v i j) 0)
    (hG : ∀ i j, ContDiffAt ℝ r (fun v => G v i j) 0) :
    ∀ i j, ContDiffAt ℝ r (fun v => (F v * G v) i j) 0 := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hF i k).mul (hG k j)

private theorem smooth_pow {F : E → Matrix I I ℝ} {r : ℕ}
    (hF : ∀ i j, ContDiffAt ℝ r (fun v => F v i j) 0) (k : ℕ) :
    ∀ i j, ContDiffAt ℝ r (fun v => (F v ^ k) i j) 0 := by
  induction k with
  | zero => intro i j; simp only [pow_zero]; exact contDiffAt_const
  | succ k ih =>
    intro i j
    simp only [pow_succ]
    exact smooth_mul ih hF i j

private theorem tangent_matrix {d : ℕ} (b : ℝ) (H C N : Matrix I I ℝ) (T : I → Sph d)
    (z : I → Amb d) (j : ℕ) (x : I) :
    let L := endpointLink H T z
    tangentTerm b H C N T z j x =
      -(b / 2) * ∑ y, (L * (-(C * N)) ^ j * C * Lᵀ) x y := by
  rw [tangent_word]
  dsimp only
  have he : word (2 * j + 3)
      (Fin.cons (endpointLink H T z) (finalLinks C (-N) (endpointLink H T z)ᵀ j)) =
        endpointLink H T z * (-(C * N)) ^ j * C * (endpointLink H T z)ᵀ := by
    rw [word, Fin.cons_zero]
    simp only [Fin.cons_succ, word_final, Matrix.mul_neg, Matrix.mul_assoc]
  rw [he]

end Matrix

theorem matAt_series {R : Finset G'} {K B Z : ℝ} (h : LinkDomain X s R K B Z)
    (hsmall : ∀ x, ∑ y, |(X.walkC s R * chordMat (X.walkA s R) (X.walkT s R)) x y| ≤ 1 / 8)
    (m : ℕ) (A : Fin m → G' → Skew n) (x : X.freeIn s R) :
    SeriesAt 8 (fun l (v : Fin m → ℝ) =>
      X.matAt {s with V := rotateSpins A v s.V} R (l + 2) x) := by
  classical
  let V := fun v : Fin m → ℝ => rotateSpins A v s.V
  let H := X.walkA s R
  let C := X.walkC s R
  let T := fun v (x : X.freeIn s R) => X.parent (V v) x
  let N := fun v => chordMat H (T v)
  let F := fun v => C * N v
  have hN (i j : X.freeIn s R) : ContDiffAt ℝ 8 (fun v => N v i j) 0 := by
    by_cases hij : X.T.dist i j ≤ X.range
    · exact (radial_jet X s h i j hij).1 m A
    · have hz := h.precision_range i j (lt_of_not_ge hij)
      have he : (fun v => N v i j) = fun _ => 0 := by
        funext v
        simp [N, H, chordMat, StepOn.walkA, hz]
      rw [he]
      exact contDiffAt_const
  have hF := smooth_mul (F := fun _ => C) (G := N) (fun _ _ => contDiffAt_const) hN
  have hV : V 0 = s.V := by
    funext y
    apply Subtype.ext
    simp [V, rotateSpins, skewRot]
  have hrow (i : X.freeIn s R) : ∑ j, |F 0 i j| ≤ 1 / 8 := by
    unfold F N T
    rw [hV]
    exact hsmall i
  have htrace (l : ℕ) : |(-1 : ℝ) ^ (l + 2) / (2 * (l + 2 + 1))| ≤ 1 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have hsTrace := matrixPower_series 8 F (fun v => F v ^ 3) (fun _ => 1)
    hF (smooth_pow hF 3) (fun _ _ => contDiffAt_const) hrow x
    (fun y => if y = x then 1 else 0) 1 zero_le_one
    (fun y => by split <;> norm_num) (fun l => (-1) ^ (l + 2) / (2 * (l + 2 + 1)))
    1 zero_le_one htrace
  have ht : SeriesAt 8 (fun l v => traceTerm C (N v) (l + 2) x) := by
    have he : (fun l v => traceTerm C (N v) (l + 2) x) =
        (fun (l : ℕ) (v : Fin m → ℝ) => (-1 : ℝ) ^ (l + 2) / (2 * (l + 2 + 1)) *
          ∑ y : X.freeIn s R, (if y = x then (1 : ℝ) else 0) *
            (F v ^ 3 * F v ^ l * (1 : Matrix (X.freeIn s R) (X.freeIn s R) ℝ)) x y) := by
      funext l v
      have hpow : F v ^ 3 * F v ^ l * 1 = F v ^ (l + 2 + 1) := by
        rw [mul_one, ← pow_add, show 3 + l = l + 2 + 1 by omega]
      rw [hpow]
      simp [traceTerm, F, ite_mul]
    rw [he]
    exact hsTrace
  have htangent (z : Config G' n → G → Amb n)
      (hz : ∀ y : X.freeIn s R, JetAt 8 X.u' (fun W => z W y) s.V (spinLinkConstant n * Z)) :
      SeriesAt 8 (fun l v => tangentTerm X.b H C (N v) (T v) (fun y => z (V v) y) (l + 2) x) := by
    let L := fun v => endpointLink H (T v) (fun y => z (V v) y)
    have hL (i j : X.freeIn s R) : ContDiffAt ℝ 8 (fun v => L v i j) 0 := by
      by_cases hij : X.T.dist i j ≤ X.range
      · exact (endpoint_jet X s h z hz i j hij).1 m A
      · have hh := h.precision_range i j (lt_of_not_ge hij)
        have he : (fun v => L v i j) = fun _ => 0 := by
          funext v
          simp [L, endpointLink, H, StepOn.walkA, hh]
        rw [he]
        exact contDiffAt_const
    let U := fun v => -F v
    have hU (i j : X.freeIn s R) : ContDiffAt ℝ 8 (fun v => U v i j) 0 :=
      (hF i j).neg
    have hrowU (i : X.freeIn s R) : ∑ j, |U 0 i j| ≤ 1 / 8 := by simpa [U] using hrow i
    have hs := matrixPower_series 8 U (fun v => L v * U v ^ 2) (fun v => C * (L v)ᵀ)
      hU (smooth_mul hL (smooth_pow hU 2))
      (smooth_mul (F := fun _ => C) (G := fun v => (L v)ᵀ)
        (fun _ _ => contDiffAt_const) (fun i j => hL j i)) hrowU x (fun _ => 1) 1 zero_le_one
      (by simp) (fun _ => -(X.b / 2)) |X.b / 2| (abs_nonneg _) (by simp)
    have he : (fun l v => tangentTerm X.b H C (N v) (T v) (fun y => z (V v) y) (l + 2) x) =
        (fun l v => -(X.b / 2) * ∑ y,
          (1 : ℝ) * ((L v * U v ^ 2) * U v ^ l * (C * (L v)ᵀ)) x y) := by
      funext l v
      rw [tangent_matrix]
      simp only [one_mul]
      have hmul : (L v * U v ^ 2) * U v ^ l * (C * (L v)ᵀ) =
          L v * U v ^ (l + 2) * C * (L v)ᵀ := by
        simp only [Matrix.mul_assoc, ← pow_add]
        rw [show 2 + l = l + 2 by omega]
      rw [hmul]
    rw [he]
    exact hs
  have hcoord := htangent (fun W => X.coord W s.q) (coordinate_jet X s h)
  have hmean := htangent (fun W => X.mu {s with V := W})
    (fun y => SquareNormal.jet_mono (h.mean y) (le_mul_of_one_le_left
      (h.small.1.trans h.small.2.2.2) (spinLinkConstant_ge n)))
  exact ht.add (hcoord.sub hmean)

/-- The finitely many restricted series can be summed before taking the derivatives. -/
theorem matTail_series {P : Finset G'} {K B Z : ℝ} (h : LinkDomain X s P K B Z)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hd : ∀ x y, 0 ≤ X.T.dist x y)
    (hA : ∀ R ⊆ P, Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y)
      K⁻¹ (X.walkA s R) K K)
    (hC : ∀ R ⊆ P, Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y)
      K⁻¹ (X.walkC s R) K K) (hsmall : K ^ 2 * B ^ 2 ≤ 1 / 8)
    (o : G') (m : ℕ) (A : Fin m → G' → Skew n) :
    let f := fun l (v : Fin m → ℝ) => matDegree X {s with V := rotateSpins A v s.V} (l + 2) o P
    SeriesAt 8 f ∧
      (fun v => X.matExp {s with V := rotateSpins A v s.V} (2 : Fin 3) o P) =ᶠ[𝓝 0]
        fun v => ∑' l, f l v := by
  classical
  let f (l : ℕ) (v : Fin m → ℝ) := matDegree X {s with V := rotateSpins A v s.V} (l + 2) o P
  let g (R : Finset G') (x : X.freeIn s R) (l : ℕ) (v : Fin m → ℝ) :=
    X.matAt {s with V := rotateSpins A v s.V} R (l + 2) x
  have hg' (R : Finset G') (hR : R ⊆ P) (x : X.freeIn s R) : SeriesAt 8 (g R x) :=
    matAt_series X s (h.restrict X s hg hc hR)
      (contracted_row_small X s (h.restrict X s hg hc hR) hd (hA R hR) (hC R hR) hsmall) m A x
  have hz : SeriesAt 8 (fun _ (_ : Fin m → ℝ) => 0) := by
    simpa using SeriesAt.sum (r := 8) (∅ : Finset Unit)
      (fun _ _ (_ : Fin m → ℝ) => 0) (by simp)
  have hsum (R : Finset G') (hR : R ∈ P.powerset) :
      SeriesAt 8 (fun l v => ∑ x : X.freeIn s R,
        if X.T.blockOf X.g X.T' x = o then g R x l v else 0) := by
    apply SeriesAt.sum
    intro x _
    by_cases hx : X.T.blockOf X.g X.T' x = o
    · simpa [hx] using hg' R (Finset.mem_powerset.mp hR) x
    · simpa [hx] using hz
  have hseries : SeriesAt 8 f := by
    unfold f matDegree StepOn.walkSum
    exact SeriesAt.sum P.powerset _ fun R hR => (hsum R hR).const_mul _
  refine ⟨hseries, ?_⟩
  have hnear : ∀ᶠ v in 𝓝 (0 : Fin m → ℝ),
      ∀ R : P.powerset, ∀ x : X.freeIn s R.val, Summable fun l => g R.val x l v := by
    rw [Filter.eventually_all]
    intro R
    rw [Filter.eventually_all]
    intro x
    exact (hg' R.val (Finset.mem_powerset.mp R.property) x).localSum
  filter_upwards [hnear] with v hv
  have hs (R : Finset G') (hR : R ∈ P.powerset) :
      Summable fun l => ∑ x : X.freeIn s R,
        if X.T.blockOf X.g X.T' x = o then g R x l v else 0 := by
    apply summable_sum
    intro x _
    by_cases hx : X.T.blockOf X.g X.T' x = o
    · simpa [hx] using hv ⟨R, hR⟩ x
    · simp [hx]
  unfold StepOn.matExp matDegree StepOn.walkSum
  simp only [ite_true]
  change (∑ R ∈ P.powerset, (-1 : ℝ) ^ (P \ R).card *
    ∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then ∑' l, g R x l v else 0) =
      ∑' l, ∑ R ∈ P.powerset, (-1 : ℝ) ^ (P \ R).card *
        ∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then g R x l v else 0
  calc
    _ = ∑ R ∈ P.powerset, ∑' l, (-1 : ℝ) ^ (P \ R).card *
        ∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then g R x l v else 0 := by
      apply Finset.sum_congr rfl
      intro R hR
      rw [tsum_mul_left]
      congr 1
      rw [Summable.tsum_finsetSum]
      · apply Finset.sum_congr rfl
        intro x _
        by_cases hx : X.T.blockOf X.g X.T' x = o <;> simp [hx]
      · intro x _
        by_cases hx : X.T.blockOf X.g X.T' x = o
        · simpa [hx] using hv ⟨R, hR⟩ x
        · simp [hx]
    _ = _ := (Summable.tsum_finsetSum (fun R hR => (hs R hR).mul_left _)).symm

end SigmaModel.ExpMatrixTerms
