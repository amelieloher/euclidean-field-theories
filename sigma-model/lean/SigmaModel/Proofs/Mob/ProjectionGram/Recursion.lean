module

public import SigmaModel.Proofs.Mob.ProjectionGram.CellPath
public import SigmaModel.Proofs.Mob.ProjectionGram.Spatial

/-! Recursive normalized moments of the path products, L5324–L5333. -/

public section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {t w n L : ℕ} [NeZero L]
variable {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

/-- Local estimates sufficient for forward moment propagation. -/
structure PathBounds (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (J p : ℕ) (E C : ℝ) : Prop where
  mollifier : IsMobMollifier ρ
  p_pos : 1 ≤ p
  E_nonneg : 0 ≤ E
  C_nonneg : 0 ≤ C
  B_large : ∀ k ≤ J, 1 ≤ B k
  scale : ∀ k ≤ J, k ≠ 0 → ∀ a (q : Config (Site t w) n),
    0 ≤ cellScale (L := L) ρ c B k a q ∧ cellScale (L := L) ρ c B k a q ≤ 2
  full_scale : ∀ k ≤ J, k ≠ 0 → costNextLevel B k ≠ 0 →
    ∀ a (q : Config (Site t w) n),
      cellScale (L := L) ρ c B k a q ≤ (B (costNextLevel B k) / B k) ^ E
  defect_big : ∀ k ≤ J, k ≠ 0 → ∀ a : Site t w,
    eLpNorm (cellDefect (L := L) (n := n) (2 * p) ρ c B k a)
      (ENNReal.ofReal (3 * (2 * E * (4 * p)) + 3)) μ ≤ ENNReal.ofReal (C * B k ^ (-(2/3 : ℝ)))
  defect_two : ∀ k ≤ J, k ≠ 0 → ∀ a : Site t w,
    eLpNorm (cellDefect (L := L) (n := n) 1 ρ c B k a)
      (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal (C * B k ^ (-(2/3 : ℝ)))

variable {ρ : ℝ → ℝ} {c : ℝ} {B : ℕ → ℝ} {J p : ℕ} {E C : ℝ}
variable (h : PathBounds (L := L) (μ := μ) ρ c B J p E C)
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- An incoming tangent vector on each parent cell. -/
structure Incoming (k : ℕ) (a : ι → Site t w) (W : ι → Config (Site t w) n → Amb n) :
    Prop where
  measurable : ∀ i, Measurable (W i)
  tangent : ∀ i q, toEuclideanLin (mobProjection (cellDir (L := L) k (a i) q)) (W i q) = W i q
  bound : k ≠ 0 → ∀ i q, ‖W i q‖ ≤ B k ^ E

/-- The microscopic terminal vector propagated from an incoming vector. -/
@[expose] def terminal (k : ℕ) (a : ι → Site t w)
    (W : ι → Config (Site t w) n → Amb n)
    (x : ι × MobOffset (L ^ k)) (q : Config (Site t w) n) : Amb n :=
  toEuclideanLin (cellProduct ρ c B k (a x.1) q x.2) (W x.1 q)

/-- The propagated incoming vector on one child. -/
@[expose] def childVector (k : ℕ) (a : ι → Site t w)
    (W : ι → Config (Site t w) n → Amb n)
    (x : ι × MobOffset (L ^ (k - costNextLevel B k))) (q : Config (Site t w) n) : Amb n :=
  cellScale (L := L) ρ c B k (a x.1) q •
    toEuclideanLin (mobProjection (cellDir (L := L) (costNextLevel B k)
      (childCorner (L := L) (costNextLevel B k) (a x.1) x.2) q)) (W x.1 q)

@[expose] def childOrigins (k : ℕ) (a : ι → Site t w)
    (x : ι × MobOffset (L ^ (k - costNextLevel B k))) : Site t w :=
  childCorner (L := L) (costNextLevel B k) (a x.1) x.2

private theorem projection_action_idem (e W : Amb n) (he : e = 0 ∨ ‖e‖ = 1) :
    toEuclideanLin (mobProjection e) (toEuclideanLin (mobProjection e) W) =
      toEuclideanLin (mobProjection e) W := by
  rw [← action_mul, projection_sq _ he]

private theorem measurable_action {Ω : Type} [MeasurableSpace Ω]
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {v : Ω → Amb n}
    (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun q => toEuclideanLin (A q) (v q)) := by
  have hm : Measurable ((fun z : Matrix (Fin n) (Fin n) ℝ × Amb n =>
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) z.1 z.2) ∘ fun q => (A q, v q)) :=
    (Matrix.continuous_uncurry_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).measurable.comp
      (hA.prodMk hv)
  convert hm using 1
  funext q
  exact (congrArg (fun f : Amb n →ₗ[ℝ] Amb n => f (v q))
    (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (A q))).symm

include h in
omit [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι] in
theorem child_incoming {k : ℕ} (hkJ : k ≤ J) (hk : k ≠ 0) {a : ι → Site t w}
    {W : ι → Config (Site t w) n → Amb n} (hW : Incoming (L := L) (B := B) (E := E) k a W) :
    Incoming (L := L) (B := B) (E := E) (costNextLevel B k)
      (childOrigins (L := L) (B := B) k a)
      (childVector (L := L) (ρ := ρ) (c := c) (B := B) k a W) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (measurable_cellScale h.mollifier c B k (a i.1)).smul
      (measurable_action (measurable_projection.comp (measurable_cellDir _ _))
        (hW.measurable i.1))
  · intro i q
    unfold childVector childOrigins
    rw [map_smul, projection_action_idem _ _ (cellDir_cases _ _ _)]
  · intro hl i q
    have hkB : 0 < B k := by linarith [h.B_large k hkJ]
    have hlB : 0 < B (costNextLevel B k) := by
      linarith [h.B_large (costNextLevel B k) ((CostAngleSpeed.next_lt (B := B) hk).le.trans hkJ)]
    unfold childVector
    rw [norm_smul, Real.norm_of_nonneg (h.scale k hkJ hk (a i.1) q).1]
    calc
      _ ≤ (B (costNextLevel B k) / B k) ^ E * B k ^ E := by
        exact mul_le_mul (h.full_scale k hkJ hk hl (a i.1) q)
          ((projection_vector_norm _ _ (cellDir_norm _ _ _)).trans (hW.bound hk i.1 q))
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [← Real.mul_rpow (by positivity) hkB.le]; field_simp

omit [Fintype ι] [Nonempty ι] in
theorem terminal_child {k : ℕ} (hk : k ≠ 0) {a : ι → Site t w}
    {W : ι → Config (Site t w) n → Amb n} (hW : Incoming (L := L) (B := B) (E := E) k a W)
    (i : ι) (x : MobOffset (L ^ (k - costNextLevel B k))) (y : MobOffset (L ^ costNextLevel B k))
    (q : Config (Site t w) n) :
    terminal (L := L) (ρ := ρ) (c := c) (B := B) k a W (i, mobChild x y) q =
      terminal (L := L) (ρ := ρ) (c := c) (B := B) (costNextLevel B k)
        (childOrigins (L := L) (B := B) k a) (childVector (L := L) (ρ := ρ) (c := c) (B := B) k a W)
        ((i,x),y) q := by
  unfold terminal childOrigins childVector
  dsimp only
  rw [cellProduct_child hk, action_smul, action_mul, hW.tangent, map_smul, ← action_mul,
    product_right_cellDir]

include h in
theorem local_recurrence {k : ℕ} (hkJ : k ≤ J) (hk : k ≠ 0) {a : ι → Site t w}
    {W : ι → Config (Site t w) n → Amb n} (hW : Incoming (L := L) (B := B) (E := E) k a W) :
    meanPower μ (4*p) (fun i q => ‖childVector (L := L) (ρ := ρ) (c := c) (B := B)
      k a W i q‖) ≤ (1 + B k ^ (-(1/2 : ℝ))) * meanPower μ (4*p) (fun i q => ‖W i q‖) +
      C ^ (3 * (2*E*(4*p)) + 3) * (B k)⁻¹ := by
  let V := childVector (L := L) (ρ := ρ) (c := c) (B := B) k a W
  let l := costNextLevel B k
  let d := L ^ (k-l)
  have hb := h.B_large k hkJ
  have hb' : 0 < B k := by linarith
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast h.p_pos
  have hp : 0 < (4*p : ℝ) := by linarith
  let F := fun i q => ‖W i q‖
  let G := fun i q => ‖V i q‖
  let D := fun i => cellDefect (L := L) (n := n) (2*p) ρ c B k (a i)
  have hV := child_incoming h hkJ hk hW
  refine meanPower_step (D := (2 : ℝ) ^ (2 * (2*p)) + 1) (G := 2 * B k ^ E) hp
    (show 0 ≤ 2*E*(4*p) by positivity [h.E_nonneg]) hb h.C_nonneg
    F D G (fun i => (hW.measurable i).norm)
    (fun i => measurable_cellDefect h.mollifier _ c B k (a i)) (fun i => (hV.measurable i).norm)
    (fun _ _ => norm_nonneg _) ?_ (fun _ _ => defect_nonneg _ _ _ _) ?_
    (fun _ _ => norm_nonneg _) ?_ (fun i => h.defect_big k hkJ hk (a i)) ?_
  · intro i q
    rw [show 2*E*(4*p)/2 = E*(4*p) by ring, Real.rpow_mul hb'.le]
    exact Real.rpow_le_rpow (norm_nonneg _) (hW.bound hk i q) hp.le
  · intro i q
    unfold D cellDefect powerDefect
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (defect_bounded (cellDir_norm _ _ _) (fun _ => cellDir_norm _ _ _)
        (h.scale k hkJ hk (a i) q).1 (h.scale k hkJ hk (a i) q).2)
  · intro i q
    change ‖V i q‖ ≤ 2 * B k ^ E
    unfold V childVector
    rw [norm_smul, Real.norm_of_nonneg (h.scale k hkJ hk (a i.1) q).1]
    exact mul_le_mul (h.scale k hkJ hk (a i.1) q).2
      ((projection_vector_norm _ _ (cellDir_norm _ _ _)).trans (hW.bound hk i.1 q))
      (norm_nonneg _) (by norm_num)
  · intro q
    rw [avg_prod]
    apply avg_mono
    intro i
    let s := cellScale (L := L) ρ c B k (a i) q
    have hpp := h.p_pos
    have hh := powerDifference_bound (r := 2*p) (by omega : 0 < 2*p)
      (cellDir_norm (L := L) k (a i) q)
      (fun x : MobOffset d => cellDir_norm (L := L) l (childCorner (L := L) l (a i) x) q)
      (h.scale k hkJ hk (a i) q).1 (h.scale k hkJ hk (a i) q).2 (W i q) (hW.tangent i q)
    have hh' := (le_abs_self _).trans hh
    unfold powerDifference at hh'
    have he : 4*p = ((2*(2*p) : ℕ) : ℝ) := by push_cast; ring
    simp only [G, V, childVector, norm_smul, Real.norm_of_nonneg (h.scale k hkJ hk (a i) q).1,
      F, D, cellDefect, avg, he, Real.rpow_natCast]
    dsimp [l,d] at hh'
    nlinarith only [hh']

omit [NeZero L] in
theorem avg_equiv {I K : Type} [Fintype I] [Fintype K] [Nonempty I] [Nonempty K]
    (e : I ≃ K) (f : K → ℝ) : avg (fun i => f (e i)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp]

theorem avg_child {s d S : ℕ} [NeZero s] [NeZero d] [NeZero S] (hs : s*d=S)
    (f : MobOffset S → ℝ) :
    avg f = avg (fun a : MobOffset d => avg (fun x : MobOffset s => f (mobChild a x))) := by
  rw [← avg_prod (fun z : MobOffset d × MobOffset s => f (mobChild z.1 z.2))]
  rw [← avg_equiv (childEquiv hs) f]
  congr 1
  funext z
  rcases z with ⟨a,x⟩
  rw [childEquiv_apply]

omit [Nonempty ι] in
theorem avg_single [Subsingleton ι] (x : ι) (f : ι → ℝ) : avg f = f x := by
  have : Nonempty ι := ⟨x⟩
  have hcard : Fintype.card ι = 1 := Fintype.card_eq_one_iff.mpr ⟨x, fun y => Subsingleton.elim _ _⟩
  unfold avg
  rw [hcard, Nat.cast_one, inv_one, one_mul, Fintype.sum_eq_single x]
  intro y hy
  exact (hy (Subsingleton.elim _ _)).elim

omit [Nonempty ι] in
theorem terminal_reindex {k : ℕ} (hk : k ≠ 0) {a : ι → Site t w}
    {W : ι → Config (Site t w) n → Amb n} (hW : Incoming (L := L) (B := B) (E := E) k a W)
    (f : (Config (Site t w) n → Amb n) → ℝ) :
    avg (fun x => f (terminal (L := L) (ρ := ρ) (c := c) (B := B) k a W x)) =
      avg (fun x => f (terminal (L := L) (ρ := ρ) (c := c) (B := B) (costNextLevel B k)
        (childOrigins (L := L) (B := B) k a) (childVector (L := L) (ρ := ρ) (c := c) (B := B)
          k a W) x)) := by
  have hs : L ^ costNextLevel B k * L ^ (k - costNextLevel B k) = L ^ k := by
    rw [← pow_add, Nat.add_sub_of_le (CostAngleSpeed.next_lt hk).le]
  rw [avg_prod, avg_prod, avg_prod]
  congr 1
  funext i
  rw [avg_child hs]
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  funext q
  exact terminal_child hk hW i x y q

omit [Nonempty ι] in
theorem terminal_zero {a : ι → Site t w} {W : ι → Config (Site t w) n → Amb n}
    (hW : Incoming (L := L) (B := B) (E := E) 0 a W)
    (f : (Config (Site t w) n → Amb n) → ℝ) :
    avg (fun x => f (terminal (L := L) (ρ := ρ) (c := c) (B := B) 0 a W x)) =
      avg (fun i => f (W i)) := by
  rw [avg_prod]
  have hsub : Subsingleton (MobOffset (L ^ 0)) := by simp only [pow_zero]; infer_instance
  congr 1
  funext i
  let x : MobOffset (L ^ 0) := (Fin.ofNat _ 0, Fin.ofNat _ 0)
  rw [avg_single x]
  congr 1
  funext q
  rw [terminal, cellProduct_zero, hW.tangent]

include h in
/-- Bound the terminal power in terms of the power at the current level. -/
theorem terminal_power :
    ∀ k ≤ J, ∀ (I : Type) [Fintype I] [Nonempty I] (a : I → Site t w)
      (W : I → Config (Site t w) n → Amb n),
      Incoming (L := L) (B := B) (E := E) k a W →
      meanPower μ (4*p) (fun i q => ‖terminal (L := L) (ρ := ρ) (c := c) (B := B)
        k a W i q‖) + C ^ (3*(2*E*(4*p))+3) ≤
      Real.exp (((costLevels B k).map fun l => B l ^ (-(1/2 : ℝ))).sum) *
        (meanPower μ (4*p) (fun i q => ‖W i q‖) + C ^ (3*(2*E*(4*p))+3)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkJ I _ _ a W hW
    let K := C ^ (3*(2*E*(4*p))+3)
    have hK : 0 ≤ K := Real.rpow_nonneg h.C_nonneg _
    have hM : 0 ≤ meanPower μ (4*p) (fun i q => ‖W i q‖) :=
      meanPower_nonneg _ fun _ _ => norm_nonneg _
    by_cases hk : k = 0
    · subst k
      unfold meanPower
      rw [terminal_zero hW (fun F => ∫ q, ‖F q‖ ^ (4*p : ℝ) ∂μ),
        costLevels, dite_eq_left rfl]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact le_mul_of_one_le_left (add_nonneg hM hK)
        (Real.one_le_exp (Real.rpow_nonneg (by linarith [h.B_large 0 hkJ]) _))
    let l := costNextLevel B k
    have hl : l < k := CostAngleSpeed.next_lt hk
    let V := childVector (L := L) (ρ := ρ) (c := c) (B := B) k a W
    let a' := childOrigins (L := L) (B := B) k a
    have hV := child_incoming h hkJ hk hW
    have hrec := ih l hl (hl.le.trans hkJ) _ a' V hV
    have hstep := local_recurrence h hkJ hk hW
    have hb := h.B_large k hkJ
    have ht : meanPower μ (4*p) (fun i q => ‖V i q‖) + K ≤
        (1 + B k ^ (-(1/2 : ℝ))) * (meanPower μ (4*p) (fun i q => ‖W i q‖) + K) := by
      have hh : (B k)⁻¹ ≤ B k ^ (-(1/2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      have hm := mul_le_mul_of_nonneg_left hh hK
      dsimp only [V, K] at hstep ⊢ hm
      nlinarith only [hstep, hm]
    have ht' := ht.trans (mul_le_mul_of_nonneg_right
      (by simpa [add_comm] using Real.add_one_le_exp (B k ^ (-(1/2 : ℝ))))
      (by linarith : 0 ≤ meanPower μ (4*p) (fun i q => ‖W i q‖) + K))
    rw [costLevels, dite_eq_right hk, List.map_cons, List.sum_cons, Real.exp_add]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht'
      (Real.exp_nonneg (((costLevels B l).map fun j => B j ^ (-(1/2 : ℝ))).sum))).trans_eq ?_)
    swap
    · dsimp [l, K]; ring
    have he : meanPower μ (4*p) (fun i q => ‖terminal (L := L) (ρ := ρ) (c := c) (B := B)
          k a W i q‖) =
        meanPower μ (4*p) (fun i q => ‖terminal (L := L) (ρ := ρ) (c := c) (B := B) l a' V i q‖) :=
      terminal_reindex hk hW (fun F => ∫ q, ‖F q‖ ^ (4*p : ℝ) ∂μ)
    rw [he]
    exact hrec

end

end SigmaModel.MobProjectionGramAux
