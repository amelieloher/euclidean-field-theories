module

public import SigmaModel.Proofs.Drift.Ward.Chart

/-!
# The formal energy as a polynomial in the chart Gram matrix

The five terms of L2181–2186 share the Gram representation used in L2351.
-/

public section

namespace SigmaModel.DriftWard

noncomputable section

open Filter
open scoped Topology

variable {X : Type} [AddCommGroup X] [Fintype X]

private def affineCorrection {m : ℕ} (r : Fin m → Site 0 0 × Site 0 0) : ℝ :=
  if m = 1 then ∑ i, dispInner (r i).1 (r i).2 else 0

private theorem weight_ge_one (s : ℝ) (hs : 0 ≤ s) (x : Site 0 0) :
    1 ≤ polyWeight s x := by
  unfold polyWeight
  have hx := Real.sqrt_nonneg (sqNorm x)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (Real.one_le_exp (mul_nonneg hs hx))

private theorem coef_abs_summable {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    Summable (fun r => |a p.1 p.2 r| * (1 + |affineCorrection r|)) := by
  obtain ⟨hσ, hsum⟩ := ha p hp
  refine summable_of_sum_le (c := C) (fun _ => by positivity) fun s => ?_
  refine (Finset.sum_le_sum fun r _ => ?_).trans (hsum s)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply add_le_add
  · exact Finset.one_le_prod₀ fun i _ =>
      one_le_mul_of_one_le_of_one_le (weight_ge_one _ hσ.le _) (weight_ge_one _ hσ.le _)
  · by_cases hh : p.2 = 1
    · simp only [affineCorrection, hh, ite_true]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (one_le_pow₀ (weight_ge_one _ (by simpa only [hh] using hσ.le) _)))
    · simp [affineCorrection, hh]

private def localGram (M : X → X → ℝ) (o x y : X) : ℝ := M x y - M o x * M o y

private def projectedLabels (P : Periods X) (o : X) (g : Bool × Bool × Bool)
    {m : ℕ} (r : Fin m → Site 0 0 × Site 0 0) : Fin m → X × X :=
  fun i => (P.proj (toLattice (toPlane (P.lift o) + sqMap g (r i).1)),
    P.proj (toLattice (toPlane (P.lift o) + sqMap g (r i).2)))

private def unitGram (P : Periods X) (o : X) (D : X → X → ℝ) : ℝ :=
  (∑ i, let b := toPlane (P.lift o)
    let x := P.proj (toLattice (b + step 0 0 i))
    let y := P.proj (toLattice (b - step 0 0 i))
    D x x + D y y) / 4

omit [AddCommGroup X] [Fintype X] in
private theorem inner_tangent_of_gram {n : ℕ} (q : Config X n) (o x y : X) :
    inner ℝ (tang (q o : Amb n) (q x : Amb n)) (tang (q o : Amb n) (q y : Amb n)) =
      localGram (fun b c => inner ℝ (q b : Amb n) (q c : Amb n)) o x y := by
  have hn : ‖(q o : Amb n)‖ = 1 := by simp
  simp only [tang, localGram, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [real_inner_comm (q x : Amb n) (q o : Amb n)]
  ring

omit [Fintype X] in
private theorem polyTerm_gram {n m : ℕ} (P : Periods X) (o : X)
    (sym : Finset (Bool × Bool × Bool)) (q : Config X n)
    (r : Fin m → Site 0 0 × Site 0 0) :
    let D := localGram (fun b c => inner ℝ (q b : Amb n) (q c : Amb n)) o
    polyTermOn sym r (toPlane (P.lift o)) (P.extend q) =
      (∑ g ∈ sym, ∏ i, D (projectedLabels P o g r i).1 (projectedLabels P o g r i).2) /
        sym.card - affineCorrection r * unitGram P o D := by
  have hp : toLattice (toPlane (P.lift o)) = P.lift o := by
    ext i
    fin_cases i <;> simp [toLattice, toPlane, coordInt] <;> rfl
  simp only [polyTermOn, projectedLabels, unitSquare, unitGram, affineCorrection,
    tangAt, Periods.extend, hp, P.proj_lift, ← real_inner_self_eq_norm_sq,
    inner_tangent_of_gram]
  split_ifs <;> simp

private theorem finite_fiber_sum {R J : Type} [Fintype J] {b : R → ℝ}
    (hb : Summable (fun r => |b r|)) (label : R → J) (v : J → ℝ) :
    Summable (fun r => b r * v (label r)) ∧
      (∑' r, b r * v (label r)) = ∑ j, (∑' r : {r // label r = j}, b r) * v j := by
  classical
  have h (j : J) : |v j| ≤ ∑ i, |v i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (v i)) (Finset.mem_univ j)
  have hs : Summable (fun r => b r * v (label r)) :=
    (hb.mul_right (∑ i, |v i|)).of_norm_bounded fun r => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (h (label r)) (abs_nonneg _)
  refine ⟨hs, ?_⟩
  rw [← (hs.hasSum.tsum_fiberwise label).tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [← tsum_mul_right]
  apply tsum_congr
  intro r
  exact congrArg (b r * ·) (congrArg v r.property)

private def gramPoly (P : Periods X) (sym : Finset (Bool × Bool × Bool))
    (a : PolyCoef) (p : ℕ × ℕ) (o : X) (M : X → X → ℝ) : ℝ :=
  let D := localGram M o
  (∑ g ∈ sym, ∑ v : Fin p.2 → X × X,
    (∑' r : {r // projectedLabels P o g r = v}, a p.1 p.2 r) *
      ∏ i, D (v i).1 (v i).2) / sym.card -
    (∑' r, a p.1 p.2 r * affineCorrection r) * unitGram P o D

private theorem gramPoly_eq {n : ℕ} (P : Periods X) (sym : Finset (Bool × Bool × Bool))
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {p : ℕ × ℕ} (hp : p ∈ polyOrders) (o : X) (q : Config X n) :
    (∑' r, a p.1 p.2 r * polyTermOn sym r (toPlane (P.lift o)) (P.extend q)) =
      gramPoly P sym a p o (fun b c => inner ℝ (q b : Amb n) (q c : Amb n)) := by
  let D := localGram (fun b c => inner ℝ (q b : Amb n) (q c : Amb n)) o
  let v (j : Fin p.2 → X × X) := ∏ i, D (j i).1 (j i).2
  have hs := coef_abs_summable ha hp
  have h₁ : Summable (fun r => |a p.1 p.2 r|) :=
    hs.of_norm_bounded fun r => by
      rw [Real.norm_eq_abs, abs_abs]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (affineCorrection r)])
  have h₂ : Summable (fun r => a p.1 p.2 r * affineCorrection r) :=
    hs.of_norm_bounded fun r => by
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      linarith
  have hfold (g : Bool × Bool × Bool) := finite_fiber_sum h₁ (projectedLabels P o g) v
  have hsum : Summable (fun r =>
      (∑ g ∈ sym, a p.1 p.2 r * v (projectedLabels P o g r)) / (sym.card : ℝ)) :=
    (summable_sum (s := sym) fun g _ => (hfold g).1).div_const _
  have hsub := h₂.mul_right (unitGram P o D)
  simp_rw [polyTerm_gram, mul_sub, ← mul_div_assoc, Finset.mul_sum, ← mul_assoc]
  change (∑' r, (((∑ g ∈ sym, a p.1 p.2 r * v (projectedLabels P o g r)) / (sym.card : ℝ)) -
    (a p.1 p.2 r * affineCorrection r) * unitGram P o D)) = _
  rw [hsum.tsum_sub hsub, tsum_div_const, tsum_mul_right,
    Summable.tsum_finsetSum (fun g _ => (hfold g).1)]
  simp only [gramPoly, (hfold _).2, v, D]

def gramEnergyCoeff (P : Periods X) (sym : Finset (Bool × Bool × Bool))
    (κ : Lattice → ℝ) (a : PolyCoef) (j : ℕ) (M : X → X → ℝ) : ℝ :=
  (if j = 0 then (∑ x, ∑ y, foldKernel P.lift P.proj (convKer κ) x y * M x y) / 2
    else 0) +
    ∑ p ∈ polyOrders.filter (fun p => 1 + p.1 - p.2 = j), ∑ o, gramPoly P sym a p o M

theorem gramEnergyCoeff_smooth (P : Periods X) (sym : Finset (Bool × Bool × Bool))
    (κ : Lattice → ℝ) (a : PolyCoef) (j : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gramEnergyCoeff P sym κ a j) := by
  unfold gramEnergyCoeff gramPoly localGram unitGram
  dsimp only
  split_ifs <;> fun_prop

theorem formalEnergy_gram_coeffs {n : ℕ} (P : Periods X)
    (sym : Finset (Bool × Bool × Bool)) (κ : Lattice → ℝ) (a : PolyCoef)
    {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C) (q : Config X n) (t : ℝ) :
    driftFormalEnergy P sym κ a q t = ∑ j : Fin 3, t ^ (j : ℕ) *
      gramEnergyCoeff P sym κ a j (fun b c => inner ℝ (q b : Amb n) (q c : Amb n)) := by
  let M (b c : X) := inner ℝ (q b : Amb n) (q c : Amb n)
  have he : (∑ p ∈ polyOrders, t ^ (1 + p.1 - p.2) * ∑ o, ∑' r,
      a p.1 p.2 r * polyTermOn sym r (toPlane (P.lift o)) (P.extend q)) =
      ∑ p ∈ polyOrders, t ^ (1 + p.1 - p.2) * ∑ o, gramPoly P sym a p o M := by
    refine Finset.sum_congr rfl fun p hp => congrArg (t ^ (1 + p.1 - p.2) * ·) ?_
    exact Finset.sum_congr rfl fun o _ => gramPoly_eq P sym ha hp o q
  unfold driftFormalEnergy
  rw [he]
  simp only [Fin.sum_univ_three, gramEnergyCoeff, polyOrders]
  norm_num [Finset.filter_insert, Finset.filter_singleton, M]
  ring

omit [AddCommGroup X] in
theorem infinitesimal_gram_energy {d : ℕ} (F : (X → X → ℝ) → ℝ)
    (hF : ContDiff ℝ ⊤ F) (w : Amb d) :
    (fun v => fderiv ℝ (F ∘ chartGram) v (rotationVelocity v w)) =ᶠ[𝓝 0] 0 := by
  filter_upwards [eventually_small_field (d := d) (X := X)] with v hv
  let V := rotationVelocity v w
  have hpath : HasDerivAt (fun t : ℝ => v + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add v
  have hder := (hF.differentiable (by simp) (chartGram v)).hasFDerivAt
  have hgram := gram_along_rotation v w hv
  have hder' : HasFDerivAt F (fderiv ℝ F (chartGram v)) (chartGram (v + (0 : ℝ) • V)) := by
    simpa only [zero_smul, add_zero] using hder
  have hzero := hder'.comp_hasDerivAt 0 hgram
  have hf : DifferentiableAt ℝ (F ∘ chartGram) v :=
    (hF.contDiffAt.comp v (chartGram_smooth hv)).differentiableAt (by simp)
  have hf' : HasFDerivAt (F ∘ chartGram) (fderiv ℝ (F ∘ chartGram) v) (v + (0 : ℝ) • V) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt 0 hpath
  exact h.unique (by simpa [V, Function.comp_def] using hzero)

end

end SigmaModel.DriftWard
