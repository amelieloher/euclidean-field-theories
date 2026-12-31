module

public import SigmaModel.Proofs.Pin.LocalBounds.Paths

/-! PinLocalBounds, L4528–L4549: deterministic row majorants from coefficient estimates. -/

public section

namespace SigmaModel.PinLocalBoundsAux

open scoped Matrix NNReal

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

private theorem single_contraction (T : Periods G) (o : G)
    (K h : LiftLabel G n → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hK : ∀ a, |K a| ≤ A * radial T o a.1 11) :
    |∑ a, h a * K a| ≤ A * Fintype.card (Bg.RotPlane n) *
      ∑ y, radial T o y 10 * ‖liftAtSite h y‖ := by
  classical
  have hrad (y : G) : radial T o y 11 ≤ radial T o y 10 := by
    have hd := Tools.dist_nonneg T o y
    unfold radial
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by linarith))
  calc
    _ ≤ ∑ a, |h a| * |K a| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun a => h a * K a) _
    _ ≤ ∑ a : LiftLabel G n, ‖liftAtSite h a.1‖ * (A * radial T o a.1 10) := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul _ ((hK a).trans (mul_le_mul_of_nonneg_left (hrad _) hA))
        (abs_nonneg _) (norm_nonneg _)
      exact PiLp.norm_apply_le (liftAtSite h a.1) a.2
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring

/-- Weighted path profile associated with a radial coefficient envelope. -/
def edgeProfile (T : Periods G) (Q : G → G → EdgeOf G → ℝ)
    (o : G) (e : EdgeOf G) : ℝ := ∑ y, radial T o y 11 * Q o y e

theorem edgeProfile_nonneg (T : Periods G) (Q : G → G → EdgeOf G → ℝ)
    (hQ : ∀ o y e, 0 ≤ Q o y e) (o : G) (e : EdgeOf G) :
    0 ≤ edgeProfile T Q o e :=
  Finset.sum_nonneg fun y _ => mul_nonneg (radial_nonneg _ _ _ _) (hQ o y e)

theorem edgeProfile_mass (T : Periods G) (Q : G → G → EdgeOf G → ℝ)
    (hm : ∀ o y, ∑ e, Q o y e = (T.graphDist o y : ℝ)) (o : G) :
    ∑ e, edgeProfile T Q o e = ∑ y, radial T o y 11 * (T.graphDist o y : ℝ) := by
  unfold edgeProfile
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hm]

private theorem pair_contraction (T : Periods G) (Q : G → G → EdgeOf G → ℝ)
    (hQ : ∀ o y e, 0 ≤ Q o y e)
    (hpath : ∀ (f : G → ℝ) o y, |f y - f o| ≤
      ∑ e, Q o y e * |f (T.tip e) - f e.1|)
    (K F : Matrix (LiftLabel G n) (LiftLabel G n) ℝ) (o : G) (A : ℝ) (hA : 0 ≤ A)
    (hrow : ∀ a b y, ∑ z, K (y, a) (z, b) = 0)
    (hcol : ∀ a b z, ∑ y, K (y, a) (z, b) = 0)
    (hK : ∀ a b, |K a b| ≤ A * radial T o a.1 11 * radial T o b.1 11) :
    |∑ a, ∑ b, F a b * K a b| ≤ A * (Fintype.card (Bg.RotPlane n) : ℝ) ^ 2 *
      ∑ e, ∑ f, edgeProfile T Q o e * edgeProfile T Q o f *
        ‖pinMixedGrad T F e f‖ := by
  classical
  have he : (∑ a, ∑ b, F a b * K a b) =
      ∑ a : Bg.RotPlane n, ∑ b : Bg.RotPlane n,
        ∑ y : G, ∑ z : G, K (y, a) (z, b) * F (y, a) (z, b) := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    conv_lhs =>
      enter [2, y]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [he]
  calc
    _ ≤ ∑ a : Bg.RotPlane n, ∑ b : Bg.RotPlane n,
        |∑ y : G, ∑ z : G, K (y, a) (z, b) * F (y, a) (z, b)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a : Bg.RotPlane n, ∑ _b : Bg.RotPlane n,
        A * ∑ e, ∑ f, edgeProfile T Q o e * edgeProfile T Q o f *
          ‖pinMixedGrad T F e f‖ := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      refine (mixed_contraction T Q hQ hpath (fun y z => K (y,a) (z,b))
        (fun y z => F (y,a) (z,b)) o A hA (hrow a b) (hcol a b)
        (fun y z => hK (y,a) (z,b))).trans ?_
      apply mul_le_mul_of_nonneg_left _ hA
      refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg
        (edgeProfile_nonneg T Q hQ o e) (edgeProfile_nonneg T Q hQ o f))
      exact PiLp.norm_apply_le (pinMixedGrad T F e f) (a,b)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

variable {L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

private theorem local_entry (order : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hT : PinPair (X.Grp (i + 1)) n) (x y : LiftLabel (X.Grp i) n)
    (Q : X.Grp (i + 1) → X.Grp (i + 1) → EdgeOf (X.Grp (i + 1)) → ℝ)
    (hQ : ∀ o y e, 0 ≤ Q o y e)
    (hpath : ∀ (f : X.Grp (i + 1) → ℝ) o y, |f y - f o| ≤
      ∑ e, Q o y e * |f ((X.per (i + 1)).tip e) - f e.1|)
    (o : X.Grp (i + 1))
    (hsingle : ∀ a, |D.pinLocalTensor order X i q V (.inl a) x y| ≤
      A * radial (X.per (i+1)) o a.1 11)
    (hpair : ∀ a b, |D.pinLocalTensor order X i q V (.inr (a,b)) x y| ≤
      A * radial (X.per (i+1)) o a.1 11 * radial (X.per (i+1)) o b.1 11)
    (hrow : ∀ a b u, ∑ v, D.pinLocalTensor order X i q V (.inr ((u,a),(v,b))) x y = 0)
    (hcol : ∀ a b v, ∑ u, D.pinLocalTensor order X i q V (.inr ((u,a),(v,b))) x y = 0) :
    |D.pinLocal order X i q V hT.1 hT.2 x y| ≤
      A * ((Fintype.card (Bg.RotPlane n) : ℝ) + 1) ^ 2 *
        ((∑ u, radial (X.per (i+1)) o u 10 * ‖liftAtSite hT.1 u‖) +
          ∑ e, ∑ f, edgeProfile (X.per (i+1)) Q o e *
            edgeProfile (X.per (i+1)) Q o f * ‖pinMixedGrad (X.per (i+1)) hT.2 e f‖) := by
  let T := X.per (i+1)
  let hw := ∑ u, radial T o u 10 * ‖liftAtSite hT.1 u‖
  let tw := ∑ e, ∑ f, edgeProfile T Q o e * edgeProfile T Q o f *
    ‖pinMixedGrad T hT.2 e f‖
  let N : ℝ := Fintype.card (Bg.RotPlane n)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hw0 : 0 ≤ hw := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (radial_nonneg _ _ _ _) (norm_nonneg _)
  have tw0 : 0 ≤ tw := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ =>
    mul_nonneg (mul_nonneg (edgeProfile_nonneg T Q hQ o e)
      (edgeProfile_nonneg T Q hQ o f)) (norm_nonneg _)
  have h₁ := single_contraction T o (fun a => D.pinLocalTensor order X i q V (.inl a) x y)
    hT.1 A hA hsingle
  have h₂ := pair_contraction T Q hQ hpath
    (fun a b => D.pinLocalTensor order X i q V (.inr (a,b)) x y)
    hT.2 o A hA hrow hcol hpair
  change |_ + _ / 2| ≤ A * (N+1)^2 * (hw+tw)
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁' : |∑ a, hT.1 a * D.pinLocalTensor order X i q V (.inl a) x y| ≤
      A * (N+1)^2 * hw := by
    refine h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) hw0)
    nlinarith [sq_nonneg N]
  have h₂' : |∑ a, ∑ b, hT.2 a b * D.pinLocalTensor order X i q V (.inr (a,b)) x y| ≤
      A * (N+1)^2 * tw := by
    refine h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) tw0)
    nlinarith
  calc
    _ ≤ A * (N+1)^2 * hw + A * (N+1)^2 * tw := by
      linarith [abs_nonneg (∑ a, ∑ b, hT.2 a b *
        D.pinLocalTensor order X i q V (.inr (a,b)) x y)]
    _ = _ := by ring

/-- A coefficient bound using fixed polynomial profiles, enough to obtain the majorants of
L4379–L4380. The bracket coefficient is tested only on the good neighbourhood. -/
structure CoefficientBounds (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) (A : ℝ) : Prop where
  single : ∀ q V (x y : LiftLabel (X.Grp i) n) (a : LiftLabel (X.Grp (i+1)) n),
    |D.pinLocalTensor order X i q V (.inl a) x y| ≤
      (spinNoise D.strength ^ 2 * A * radial (X.per i) x.1 y.1 10) *
      radial (X.per (i+1)) ((X.per i).blockOf D.grid (X.per (i+1)) x.1) a.1 11
  pair : ∀ q V (x y : LiftLabel (X.Grp i) n) (a b : LiftLabel (X.Grp (i+1)) n),
    |D.pinLocalTensor order X i q V (.inr (a,b)) x y| ≤
      (spinNoise D.strength ^ 2 * A * radial (X.per i) x.1 y.1 10) *
      radial (X.per (i+1)) ((X.per i).blockOf D.grid (X.per (i+1)) x.1) a.1 11 *
      radial (X.per (i+1)) ((X.per i).blockOf D.grid (X.per (i+1)) x.1) b.1 11
  bracket : ∀ q V (x : LiftLabel (X.Grp i) n)
      (a b : LiftLabel (X.Grp (i+1)) n),
    X.LiftGood D.grid D.strength D.nextStrength i
      (X.liftBlocks D.grid i x.1 (Real.log D.strength ^ 25)) q V →
    |pinSource (D.kernel X i) q V (.inr (a,b)) x| ≤
      A * radial (X.per (i+1)) ((X.per i).blockOf D.grid (X.per (i+1)) x.1) a.1 11 *
      radial (X.per (i+1)) ((X.per i).blockOf D.grid (X.per (i+1)) x.1) b.1 11

/-- The two zero marginals of both sorts of pair coefficients. -/
structure ZeroMarginals (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) : Prop where
  tensorRow : ∀ q V x y a b u,
    ∑ v, D.pinLocalTensor order X i q V (.inr ((u,a),(v,b))) x y = 0
  tensorCol : ∀ q V x y a b v,
    ∑ u, D.pinLocalTensor order X i q V (.inr ((u,a),(v,b))) x y = 0
  bracketRow : ∀ q V x a b u,
    ∑ v, pinSource (D.kernel X i) q V (.inr ((u,a),(v,b))) x = 0
  bracketCol : ∀ q V x a b v,
    ∑ u, pinSource (D.kernel X i) q V (.inr ((u,a),(v,b))) x = 0

private theorem sum_block_bounds (order : ℕ) (A M : ℝ) (hA : 0 ≤ A) (_hM : 0 ≤ M)
    (hc : CoefficientBounds D order X i A) (hz : ZeroMarginals D order X i)
    (hmass : ∀ x, ∑ y, radial (X.per i) x y 10 ≤ M)
    (Q : X.Grp (i + 1) → X.Grp (i + 1) → EdgeOf (X.Grp (i + 1)) → ℝ)
    (hQ : ∀ o y e, 0 ≤ Q o y e)
    (hpath : ∀ (f : X.Grp (i + 1) → ℝ) o y, |f y - f o| ≤
      ∑ e, Q o y e * |f ((X.per (i + 1)).tip e) - f e.1|)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hT : PinPair (X.Grp (i + 1)) n) (x : X.Grp i) :
    let o := (X.per i).blockOf D.grid (X.per (i+1)) x
    let hw := ∑ u, radial (X.per (i+1)) o u 10 * ‖liftAtSite hT.1 u‖
    let tw := ∑ e, ∑ f, edgeProfile (X.per (i+1)) Q o e *
      edgeProfile (X.per (i+1)) Q o f * ‖pinMixedGrad (X.per (i+1)) hT.2 e f‖
    ∑ y, ‖pinBlock (D.pinLocal order X i q V hT.1 hT.2) x y‖ ≤
      spinNoise D.strength ^ 2 * (A * ((Fintype.card (Bg.RotPlane n) : ℝ) + 1)^4 *
        (M+1)) * (hw + tw) := by
  intro o hw tw
  let N : ℝ := Fintype.card (Bg.RotPlane n)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hw0 : 0 ≤ hw := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (radial_nonneg _ _ _ _) (norm_nonneg _)
  have tw0 : 0 ≤ tw := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ =>
    mul_nonneg (mul_nonneg (edgeProfile_nonneg _ Q hQ o e)
      (edgeProfile_nonneg _ Q hQ o f)) (norm_nonneg _)
  have hb (y : X.Grp i) : ‖pinBlock (D.pinLocal order X i q V hT.1 hT.2) x y‖ ≤
      spinNoise D.strength ^ 2 * A * (N+1)^4 *
        radial (X.per i) x y 10 * (hw+tw) := by
    refine (LiftEdge.norm_le_sum_abs _).trans ?_
    let a := spinNoise D.strength ^ 2 * A * radial (X.per i) x y 10
    have ha : 0 ≤ a := mul_nonneg (mul_nonneg (sq_nonneg _) hA) (radial_nonneg _ _ _ _)
    calc
      _ ≤ ∑ _j : Bg.RotPlane n × Bg.RotPlane n, a * (N+1)^2 * (hw+tw) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact local_entry (D := D) order a ha q V hT (x,j.1) (y,j.2) Q hQ hpath o
          (hc.single q V _ _) (hc.pair q V _ _) (hz.tensorRow q V _ _) (hz.tensorCol q V _ _)
      _ = N^2 * a * (N+1)^2 * (hw+tw) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
          Nat.cast_mul]
        dsimp only [N]
        ring
      _ ≤ (N+1)^2 * a * (N+1)^2 * (hw+tw) := by
        gcongr
        nlinarith
      _ = _ := by dsimp only [a]; ring
  refine (Finset.sum_le_sum fun y _ => hb y).trans ?_
  calc
    _ = spinNoise D.strength ^ 2 * A * (N+1)^4 * (hw+tw) *
        (∑ y, radial (X.per i) x y 10) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ ≤ spinNoise D.strength ^ 2 * A * (N+1)^4 * (hw+tw) * (M+1) :=
      mul_le_mul_of_nonneg_left ((hmass x).trans (by linarith)) (by positivity)
    _ = _ := by ring

private theorem bracket_bound (order : ℕ) (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hc : CoefficientBounds D order X i A) (hz : ZeroMarginals D order X i)
    (Q : X.Grp (i + 1) → X.Grp (i + 1) → EdgeOf (X.Grp (i + 1)) → ℝ)
    (hQ : ∀ o y e, 0 ≤ Q o y e)
    (hpath : ∀ (f : X.Grp (i + 1) → ℝ) o y, |f y - f o| ≤
      ∑ e, Q o y e * |f ((X.per (i + 1)).tip e) - f e.1|)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (F : Matrix (LiftLabel (X.Grp (i+1)) n) (LiftLabel (X.Grp (i+1)) n) ℝ)
    (x : X.Grp i)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i
      (X.liftBlocks D.grid i x (Real.log D.strength ^ 25)) q V) :
    let o := (X.per i).blockOf D.grid (X.per (i+1)) x
    ‖liftAtSite (pinBracketTwo (D.kernel X i) F q V) x‖ ≤
      (A * ((Fintype.card (Bg.RotPlane n) : ℝ) + 1)^4 * (M+1)) *
        ∑ e, ∑ f, edgeProfile (X.per (i+1)) Q o e *
        edgeProfile (X.per (i+1)) Q o f * ‖pinMixedGrad (X.per (i+1)) F e f‖ := by
  intro o
  let N : ℝ := Fintype.card (Bg.RotPlane n)
  let tw := ∑ e, ∑ f, edgeProfile (X.per (i+1)) Q o e *
        edgeProfile (X.per (i+1)) Q o f * ‖pinMixedGrad (X.per (i+1)) F e f‖
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have tw0 : 0 ≤ tw := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ =>
    mul_nonneg (mul_nonneg (edgeProfile_nonneg _ Q hQ o e)
      (edgeProfile_nonneg _ Q hQ o f)) (norm_nonneg _)
  have h (j : Bg.RotPlane n) :
      |liftAtSite (pinBracketTwo (D.kernel X i) F q V) x j| ≤ A * N^2 * tw := by
    have hpair := pair_contraction (X.per (i+1)) Q hQ hpath
      (fun a b => pinSource (D.kernel X i) q V (.inr (a,b)) (x,j))
      F o A hA (hz.bracketRow q V (x,j)) (hz.bracketCol q V (x,j))
      (fun a b => hc.bracket q V (x,j) a b hg)
    change |(∑ a, ∑ b, F a b * pinSource (D.kernel X i) q V (.inr (a,b)) (x,j)) / 2| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg (∑ a, ∑ b, F a b *
      pinSource (D.kernel X i) q V (.inr (a,b)) (x,j))]
  refine (LiftEdge.norm_le_sum_abs _).trans ?_
  calc
    _ ≤ ∑ _j : Bg.RotPlane n, A * N^2 * tw := Finset.sum_le_sum fun j _ => h j
    _ = A * N^3 * tw := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [N]
      ring
    _ ≤ A * (N+1)^4 * (M+1) * tw := by
      have h₁ : N^3 ≤ (N+1)^3 := pow_le_pow_left₀ hN (by linarith) _
      have h₂ : (N+1)^3 ≤ (N+1)^4 := pow_le_pow_right₀ (by linarith) (by decide)
      calc
        _ ≤ A * (N+1)^4 * tw := by gcongr; exact h₁.trans h₂
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hA (pow_nonneg (by linarith :
          0 ≤ N+1) 4)) tw0]

/-- The fixed row bounds follow from the separable coefficient estimates and two zero marginals. -/
theorem majorized_of_coefficients (order : ℕ) (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hc : CoefficientBounds D order X i A) (hz : ZeroMarginals D order X i)
    (hmass : ∀ x, ∑ y, radial (X.per i) x y 10 ≤ M)
    (hpathMass : ∀ o, ∑ y, radial (X.per (i+1)) o y 11 *
      ((X.per (i+1)).graphDist o y : ℝ) ≤ 2*M)
    (hsiteMass : ∀ o, ∑ y, radial (X.per (i+1)) o y 10 ≤ M) :
    let C := A * ((Fintype.card (Bg.RotPlane n) : ℝ) + 1)^4 * (M+1)
    PinLocalMajorized D order X i (C*M + C*(2*M)^2 + 1) := by
  intro C
  let P := X.per (i+1)
  let o (x : X.Grp i) := (X.per i).blockOf D.grid P x
  obtain ⟨Q, hQ, hm, _, hpath⟩ := LiftGradientPaths.exists_path_weights (E := ℝ) P
  have hp : ∀ (f : X.Grp (i+1) → ℝ) z y, |f y - f z| ≤
      ∑ e, Q z y e * |f (P.tip e) - f e.1| := by
    simpa only [Real.norm_eq_abs, Periods.tip] using hpath
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let W (x : X.Grp i) (y : X.Grp (i+1)) : ℝ≥0 :=
    ⟨C * radial P (o x) y 10, mul_nonneg hC (radial_nonneg _ _ _ _)⟩
  let W₂ (x : X.Grp i) (e f : EdgeOf (X.Grp (i+1))) : ℝ≥0 :=
    ⟨C * (edgeProfile P Q (o x) e * edgeProfile P Q (o x) f),
      mul_nonneg hC (mul_nonneg (edgeProfile_nonneg P Q hQ _ _)
        (edgeProfile_nonneg P Q hQ _ _))⟩
  refine ⟨W, W₂, ?_, ?_, ?_⟩
  · intro x
    change ∑ y, C * radial P (o x) y 10 ≤ _
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hsiteMass (o x)) hC).trans
      (by linarith [mul_nonneg hC (sq_nonneg (2*M))])
  · intro x
    change ∑ e, ∑ f, C * (edgeProfile P Q (o x) e * edgeProfile P Q (o x) f) ≤ _
    have he : (∑ e, ∑ f, C * (edgeProfile P Q (o x) e * edgeProfile P Q (o x) f)) =
        C * (∑ e, edgeProfile P Q (o x) e) ^ 2 := by
      simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring
    rw [he, edgeProfile_mass P Q hm]
    have h := hpathMass (o x)
    have h0 : 0 ≤ ∑ y, radial P (o x) y 11 * (P.graphDist (o x) y : ℝ) :=
      Finset.sum_nonneg fun y _ => mul_nonneg (radial_nonneg _ _ _ _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul h h h0 (by positivity)) hC]
  · intro q V hT _ x
    constructor
    · have h := sum_block_bounds order A M hA hM hc hz hmass Q hQ hp q V hT x
      change _ ≤ spinNoise D.strength ^ 2 *
        ((∑ y, (C * radial P (o x) y 10) * ‖liftAtSite hT.1 y‖) +
          ∑ e, ∑ f, (C * (edgeProfile P Q (o x) e * edgeProfile P Q (o x) f)) *
            ‖pinMixedGrad P hT.2 e f‖)
      simp_rw [mul_assoc C, ← Finset.mul_sum, ← mul_add]
      exact h.trans_eq (by dsimp only [C, o, P]; ring)
    · intro hg
      have h := bracket_bound order A M hA hM hc hz Q hQ hp q V hT.2 x hg
      change _ ≤ ∑ e, ∑ f, (C * (edgeProfile P Q (o x) e * edgeProfile P Q (o x) f)) *
        ‖pinMixedGrad P hT.2 e f‖
      simp_rw [mul_assoc C, ← Finset.mul_sum]
      exact h

end

end SigmaModel.PinLocalBoundsAux
