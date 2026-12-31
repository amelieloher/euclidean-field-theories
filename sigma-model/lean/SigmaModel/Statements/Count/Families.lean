module

public import SigmaModel.Statements.Count.Kernels
public import SigmaModel.Statements.Step.Poly
public import SigmaModel.Statements.Drift.StepDifference

/-! # l.count.common/poly (L6767, L6823–L6857) -/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- Change of the distance: `c' d' ≤ a d + k`. -/
theorem kernelLe_weight {X Y : Type*} {d d' : X → Y → ℝ} {a c' k r c : ℝ} {A : X → Y → ℝ}
    (hd : ∀ x y, c' * d' x y ≤ a * d x y + k) (h : KernelLe d a A r c) :
    KernelLe d' c' A (Real.exp k * r) (Real.exp k * c) := by
  have key : ∀ x y, Real.exp (c' * d' x y) * ‖A x y‖ ≤
      Real.exp k * (Real.exp (a * d x y) * ‖A x y‖) := fun x y => by
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hd x y])) (norm_nonneg _)
  have h0 : ∀ x y, 0 ≤ Real.exp (c' * d' x y) * ‖A x y‖ := fun x y => by positivity
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have hs := Summable.of_nonneg_of_le (h0 x) (key x) ((h.1 x).1.mul_left _)
    exact ⟨hs, (hs.tsum_le_tsum (key x) ((h.1 x).1.mul_left _)).trans (by
      rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (h.1 x).2 (Real.exp_pos _).le)⟩
  · have hs := Summable.of_nonneg_of_le (h0 · y) (key · y) ((h.2 y).1.mul_left _)
    exact ⟨hs, (hs.tsum_le_tsum (key · y) ((h.2 y).1.mul_left _)).trans (by
      rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (h.2 y).2 (Real.exp_pos _).le)⟩

theorem kernelLe_of_sums {X Y : Type*} {d : X → Y → ℝ} {a r c : ℝ} {A : X → Y → ℝ}
    (h1 : ∀ x (S : Finset Y), ∑ y ∈ S, Real.exp (a * d x y) * ‖A x y‖ ≤ r)
    (h2 : ∀ y (S : Finset X), ∑ x ∈ S, Real.exp (a * d x y) * ‖A x y‖ ≤ c) :
    KernelLe d a A r c :=
  ⟨fun x => ⟨summable_of_sum_le (fun _ => by positivity) (h1 x),
      (summable_of_sum_le (fun _ => by positivity) (h1 x)).tsum_le_of_sum_le (h1 x)⟩,
    fun y => ⟨summable_of_sum_le (fun _ => by positivity) (h2 y),
      (summable_of_sum_le (fun _ => by positivity) (h2 y)).tsum_le_of_sum_le (h2 y)⟩⟩

theorem euclNorm_neg (x : Lattice) : euclNorm (-x) = euclNorm x := by simp [euclNorm]

theorem euclNorm_sub_comm (x y : Lattice) : euclNorm (x - y) = euclNorm (y - x) := by
  rw [← euclNorm_neg, neg_sub]

theorem plane_dist (x y : Lattice) : Periods.plane.dist x y = euclNorm (y - x) := by
  have hz : ∀ z : {z : Lattice // Periods.plane.proj z = y - x}, euclNorm z = euclNorm (y - x) :=
    fun z => congrArg euclNorm z.2
  have : Nonempty {z : Lattice // Periods.plane.proj z = y - x} := ⟨⟨y - x, rfl⟩⟩
  rw [Periods.dist, iInf_congr hz, ciInf_const]

theorem edgeKer_kernelLe {β β' : EdgeCoef} {a t : ℝ} (h : β.DistLe β' a t) :
    KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) a
      (fun e f => edgeKer β e f - edgeKer β' e f) t t := by
  classical
  have key : ∀ (S : Finset (Lattice × Fin 2 × Fin 2)),
      ∑ p ∈ S, Real.exp (a * euclNorm p.1) * |β p.1 p.2.1 p.2.2 - β' p.1 p.2.1 p.2.2| ≤ t := by
    intro S
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := S.image Prod.fst ×ˢ Finset.univ)
      (fun p hp => by simp only [Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true]
                      exact ⟨p, hp, rfl⟩) (fun _ _ _ => by positivity)).trans ?_
    rw [Finset.sum_product]
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) (h (S.image Prod.fst))
    simp only [← Finset.mul_sum, Fintype.sum_prod_type]
    exact le_rfl
  refine kernelLe_of_sums (fun e S => ?_) (fun f S => ?_)
  · have hi : Set.InjOn (fun f : EdgeOf Lattice => (f.1 - e.1, e.2, f.2)) S := by
      rintro ⟨x, μ⟩ _ ⟨y, ν⟩ _ h
      simp only [Prod.mk.injEq, sub_left_inj, true_and] at h
      exact Prod.ext h.1 h.2
    refine le_trans (le_of_eq ?_) (key (S.image fun f => (f.1 - e.1, e.2, f.2)))
    rw [Finset.sum_image hi]
    exact Finset.sum_congr rfl fun f _ => by rw [euclNorm_sub_comm]; rfl
  · have hi : Set.InjOn (fun e : EdgeOf Lattice => (f.1 - e.1, e.2, f.2)) S := by
      rintro ⟨x, μ⟩ _ ⟨y, ν⟩ _ h
      simp only [Prod.mk.injEq, sub_right_inj, and_true] at h
      exact Prod.ext h.1 h.2
    refine le_trans (le_of_eq ?_) (key (S.image fun e => (f.1 - e.1, e.2, f.2)))
    rw [Finset.sum_image hi]
    exact Finset.sum_congr rfl fun e _ => by rw [euclNorm_sub_comm]; rfl

theorem ordinary_mat (φ : ℝ → ℝ) (L : ℕ) (Y : Lattice) (μ : Fin 2) :
    ((ordinaryGrid φ L).mat *ᵥ Y) μ = L * Y μ := by
  fin_cases μ <;> simp [ordinaryGrid, StepGrid.mat, Matrix.mulVec, dotProduct]

theorem ordinary_base (φ : ℝ → ℝ) (L : ℕ) (Y : Lattice) (μ : Fin 2) :
    Periods.plane.blockBase (ordinaryGrid φ L) Periods.plane Y μ = L * Y μ := by
  rw [← ordinary_mat φ L Y μ]
  simp [Periods.blockBase, Periods.siteOf, Periods.plane]

theorem sqrt_add_le (a b c d e : ℝ) (he : 0 ≤ e) (hc : c ^ 2 + d ^ 2 ≤ e ^ 2) :
    √((a + c) ^ 2 + (b + d) ^ 2) ≤ √(a ^ 2 + b ^ 2) + e := by
  have h0 := Real.sqrt_nonneg (a ^ 2 + b ^ 2)
  have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  have h2 : a * c + b * d ≤ √(a ^ 2 + b ^ 2) * e := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (a * d - b * c), mul_le_mul_of_nonneg_left hc
      (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)]
  nlinarith

theorem dist_base_le (φ : ℝ → ℝ) {L : ℕ} (hL : 1 ≤ L) (x Y : Lattice) :
    Periods.plane.dist x (Periods.plane.blockBase (ordinaryGrid φ L) Periods.plane Y) ≤
      (ordinaryGrid φ L).centreDist x Y + L := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [plane_dist, euclNorm_sub_comm, euclNorm, StepGrid.centreDist]
  have c0 : (ordinaryGrid φ L).centre Y 0 = (L - 1) / 2 + L * Y 0 := by
    have := ordinary_mat φ L Y 0
    simp only [StepGrid.centre, this]
    simp [StepGrid.twiceCentre, ordinaryGrid]
  have c1 : (ordinaryGrid φ L).centre Y 1 = (L - 1) / 2 + L * Y 1 := by
    have := ordinary_mat φ L Y 1
    simp only [StepGrid.centre, this]
    simp [StepGrid.twiceCentre, ordinaryGrid]
  rw [c0, c1, Pi.sub_apply, Pi.sub_apply, ordinary_base, ordinary_base]
  push_cast
  have := sqrt_add_le (x 0 - ((L - 1) / 2 + L * Y 0 : ℝ)) (x 1 - ((L - 1) / 2 + L * Y 1 : ℝ))
    ((L - 1) / 2) ((L - 1) / 2) L (by linarith) (by nlinarith)
  convert this using 3 <;> ring

theorem dist_base_base (φ : ℝ → ℝ) (L : ℕ) (Y Z : Lattice) :
    Periods.plane.dist (Periods.plane.blockBase (ordinaryGrid φ L) Periods.plane Y)
      (Periods.plane.blockBase (ordinaryGrid φ L) Periods.plane Z) = L * euclNorm (Y - Z) := by
  rw [plane_dist, euclNorm_sub_comm, euclNorm, euclNorm, Pi.sub_apply, Pi.sub_apply, ordinary_base,
    ordinary_base, ordinary_base, ordinary_base]
  push_cast
  rw [show ((L : ℝ) * Y 0 - L * Z 0) ^ 2 + (L * Y 1 - L * Z 1) ^ 2 =
    L ^ 2 * (((Y - Z) 0 : ℤ) ^ 2 + ((Y - Z) 1 : ℤ) ^ 2) by push_cast [Pi.sub_apply]; ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **From Section 4 to Section 6**: the differences of `CountTower.DiffLe` at the levels `i, i+1`
are small in the sense of `FormalBox`, at the rate `a / L`. -/
theorem CountTower.DiffLe.smallOn {T U : CountTower} {φ : ℝ → ℝ} {L i : ℕ} {a t : ℝ}
    (hL : 1 ≤ L) (ha : 0 ≤ a) (h : T.DiffLe U (ordinaryGrid φ L) i a t)
    (h' : T.DiffLe U (ordinaryGrid φ L) (i + 1) a t)
    (hT : (T.formal.ops i).avg = (ordinaryGrid φ L).avg ∧
      (T.formal.ops i).root = edgeKer (T.root i) ∧
      (T.formal.ops i).root' = edgeKer (T.root (i + 1)))
    (hU : (U.formal.ops i).avg = (ordinaryGrid φ L).avg ∧
      (U.formal.ops i).root = edgeKer (U.root i) ∧
      (U.formal.ops i).root' = edgeKer (U.root (i + 1))) :
    ((T.formal.ops i).sub (U.formal.ops i)).SmallOn (ordinaryGrid φ L) Periods.plane Periods.plane
      (a / L) (Real.exp a * t) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have haL : a / L ≤ a := div_le_self ha hL'
  have ha0 : 0 ≤ a / L := by positivity
  have ht : 0 ≤ t := by simpa using h.form ∅
  have e : a / L * L = a := by field_simp
  have mono : ∀ x : ℝ, 0 ≤ x → a / L * x ≤ a * x + a := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_right haL hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine kernelLe_weight (fun x y => ?_) h.ops.cov
    rw [plane_dist, euclNorm_sub_comm]; exact mono _ (euclNorm_nonneg _)
  · refine kernelLe_weight (fun x Y => ?_) h.ops.pred
    have := mul_le_mul_of_nonneg_left (dist_base_le φ hL x Y) ha0
    have e2 : a * ((ordinaryGrid φ L).centreDist x Y / (ordinaryGrid φ L).side) =
        a / L * (ordinaryGrid φ L).centreDist x Y := by
      change a * (_ / (L : ℝ)) = _; ring
    rw [e2]; linarith
  · have : ((T.formal.ops i).sub (U.formal.ops i)).avg = fun _ _ => 0 := by
      funext x y; simp [StepOps.sub, hT.1, hU.1]
    rw [this]
    exact kernelLe_of_sums (fun _ _ => by simp; positivity) (fun _ _ => by simp; positivity)
  · have := edgeKer_kernelLe h.root
    rw [← hT.2.1, ← hU.2.1] at this
    refine kernelLe_weight (fun x y => ?_) this
    rw [plane_dist, euclNorm_sub_comm]; exact mono _ (euclNorm_nonneg _)
  · have := edgeKer_kernelLe h'.root
    rw [← hT.2.2, ← hU.2.2] at this
    refine kernelLe_weight (fun x y => ?_) this
    rw [plane_dist, euclNorm_sub_comm]; exact mono _ (euclNorm_nonneg _)
  · refine kernelLe_weight (fun x r => ?_) h.ops.isoM
    rcases x with x | x
    · have h1 := mul_le_mul_of_nonneg_left (dist_base_le φ hL (rowSite x) (rowSite r)) ha0
      have h2 : a / L * (ordinaryGrid φ L).centreDist (rowSite x) (rowSite r) ≤
          a * (ordinaryGrid φ L).centreDist (rowSite x) (rowSite r) :=
        mul_le_mul_of_nonneg_right haL (Real.sqrt_nonneg _)
      simp only [Sum.elim_inl]; linarith
    · simp only [Sum.elim_inr, dist_base_base]
      rw [← mul_assoc, e]; linarith
  · refine kernelLe_weight (fun x r => ?_) h.ops.isoN
    rw [plane_dist, euclNorm_sub_comm]; exact mono _ (euclNorm_nonneg _)

theorem CountTower.DiffLe.symm {T U : CountTower} {g : StepGrid} {i : ℕ} {a t : ℝ}
    (h : T.DiffLe U g i a t) : U.DiffLe T g i a t := by
  refine ⟨fun S => ?_, fun S => ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa only [abs_sub_comm] using h.form S
  · simpa only [abs_sub_comm] using h.root S
  · simpa only [KernelLe, Bg.KernelBound, norm_sub_rev] using h.ops.cov
  · simpa only [KernelLe, Bg.KernelBound, norm_sub_rev] using h.ops.pred
  · simpa only [KernelLe, Bg.KernelBound, norm_sub_rev] using h.ops.isoM
  · simpa only [KernelLe, Bg.KernelBound, norm_sub_rev] using h.ops.isoN

/-- l.count.common/poly (L6767, L6823-L6857). The five families of any two of the three calculations
approach each other geometrically, and so do `α, ζ`, also at level zero (L6934-L6938). `FormalBox`
is used at the rate `a / L` of the kernel differences: with equal symmetries for two inclined
calculations, and with `Finset.univ` against `turnCodes` for the ordinary one. -/
def CountCommonFamilies.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ 𝒞 : StepClass, ∃ L₀ : ℕ, ∀ (φ : ℝ → ℝ), ∀ L ≥ L₀,
    ∀ a C ρ : ℝ, 0 < a → 0 < C → 0 < ρ → ρ < 1 →
    ∃ (σ 𝒜 : ℕ × ℕ → ℝ) (C' ρ' : ℝ), (∀ p, 0 < σ p ∧ 0 ≤ 𝒜 p) ∧ 0 < C' ∧ 0 < ρ' ∧ ρ' < 1 ∧
    ∀ (g h : CountGridKind) (T U : CountTower),
      T.IsRegular g φ n L 𝒞 → U.IsRegular h φ n L 𝒞 →
      (∀ i, 0 < i → T.DiffLe U (ordinaryGrid φ L) i a (C * ρ ^ i)) →
      (∀ i, InBox σ 𝒜 (T.formal.poly i) ∧ InBox σ 𝒜 (U.formal.poly i) ∧
        |T.formal.α i| + |T.formal.ζ i| ≤ C') ∧
      (∀ i, 0 < i → InBox σ (fun _ => C' * ρ' ^ i) (T.formal.poly i - U.formal.poly i)) ∧
      ∀ i, |T.formal.α i - U.formal.α i| + |T.formal.ζ i - U.formal.ζ i| ≤ C' * ρ' ^ i

/-- The place of a family in the triangular order. -/
def polyIndex (p : ℕ × ℕ) : Fin 5 := ⟨polyRank p, by unfold polyRank; split_ifs <;> omega⟩

theorem polyIndex_sum (E : Fin 5 → ℝ) : ∑ q ∈ polyOrders, E (polyIndex q) = ∑ k, E k := by
  simp [polyOrders, polyIndex, polyRank, Fin.sum_univ_five]
  ring

theorem polyIndex_sum_lt (E : Fin 5 → ℝ) (p : ℕ × ℕ) :
    ∑ q ∈ polyOrders.filter (fun q => polyRank q < polyRank p), E (polyIndex q) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => k < polyIndex p), E k := by
  have h : ∀ q, polyRank q < polyRank p ↔ polyIndex q < polyIndex p := fun q => Iff.rfl
  simp only [h]
  generalize polyIndex p = j
  rw [Finset.sum_filter, Finset.sum_filter, polyIndex_sum (fun k => if k < j then E k else 0)]

theorem familyLe_mono {σ N N' : ℝ} {h : ℕ} {a : (Fin h → Site 0 0 × Site 0 0) → ℝ} (hN : N ≤ N')
    (H : FamilyLe σ N a) : FamilyLe σ N' a := fun S => (H S).trans hN

theorem pairWeight_nonneg (σ : ℝ) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    0 ≤ pairWeight σ r := by
  have hw : ∀ x, 0 ≤ polyWeight σ x := fun x => by unfold polyWeight; positivity
  unfold pairWeight
  refine add_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (hw _) (hw _)) ?_
  split_ifs
  · exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)
  · exact le_rfl

theorem familyLe_sub {σ N N' : ℝ} {h : ℕ} {a b : (Fin h → Site 0 0 × Site 0 0) → ℝ}
    (H : FamilyLe σ N a) (H' : FamilyLe σ N' b) : FamilyLe σ (N + N') (a - b) := fun S => by
  refine le_trans ?_ (add_le_add (H S) (H' S))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (pairWeight_nonneg _ _)

theorem familyLe_neg {σ N : ℝ} {h : ℕ} {a b : (Fin h → Site 0 0 × Site 0 0) → ℝ}
    (H : FamilyLe σ N (a - b)) : FamilyLe σ N (b - a) := fun S => by
  simpa only [Pi.sub_apply, abs_sub_comm] using H S

theorem countCommonFamilies (hBox : FormalBox.Stmt) (hSym : FormalSymmetry.Stmt)
    (hDecay : DriftTriangularDecay.Stmt) : CountCommonFamilies.Stmt := by
  intro n hn 𝒞
  obtain ⟨ℓ₀, hBox⟩ := hBox 𝒞 n
  refine ⟨max 1 ℓ₀, fun φ L hL a C ρ ha hC hρ hρ1 => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLℓ : ℓ₀ ≤ L := (le_max_right _ _).trans hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  obtain ⟨σ, 𝒜, K, hσ, hK, hBox⟩ := hBox (5 * L) (a / L) (by positivity)
  let S𝒜 : ℝ := ∑ p ∈ polyOrders, 𝒜 p
  have hS𝒜 : 0 ≤ S𝒜 := Finset.sum_nonneg fun p _ => (hσ p).2
  have h𝒜 : ∀ p ∈ polyOrders, 𝒜 p ≤ S𝒜 := fun p hp =>
    Finset.single_le_sum (f := 𝒜) (fun q _ => (hσ q).2) hp
  let ρ' : ℝ := (max ρ (1 / 2) + 1) / 2
  have hm1 : max ρ (1 / 2) < 1 := max_lt hρ1 (by norm_num)
  have hρρ' : ρ < ρ' := by have := le_max_left ρ (1 / 2); simp only [ρ']; linarith
  have hhρ' : (1 / 2 : ℝ) < ρ' := by have := le_max_right ρ (1 / 2); simp only [ρ']; linarith
  have hρ'1 : ρ' < 1 := by simp only [ρ']; linarith
  have hρ'0 : 0 < ρ' := hρ.trans hρρ'
  let A : ℝ := K * (Real.exp a * C + 1)
  have hA : 0 ≤ A := by positivity
  obtain ⟨D, hD, hDecay⟩ := hDecay 5 A (2 * S𝒜) (1 / 2) ρ ρ' hA (by positivity) (by norm_num) hρ.le
    hhρ' hρρ' hρ'1
  let C' : ℝ := (D + 2 * K + K * (Real.exp a * C + 5 * D) + 1) / ρ'
  have hC'0 : 0 < C' := by positivity
  have hD' : D + 2 * K + K * (Real.exp a * C + 5 * D) + 1 = C' * ρ' := by
    simp only [C']; field_simp
  refine ⟨σ, 𝒜, C', ρ', hσ, hC'0, hρ'0, hρ'1, ?_⟩
  -- the box
  have side : ∀ (g : CountGridKind) i, ℓ₀ ≤ (g.grid φ L i).side ∧ (g.grid φ L i).side ≤ 5 * L := by
    intro g i
    cases i with
    | succ i => exact ⟨hLℓ, by change L ≤ _; omega⟩
    | zero => cases g <;> simp [CountGridKind.grid, ordinaryGrid, inclinedGrid,
        reflectedInclinedGrid, StepGrid.swapGrid] <;> omega
  have box : ∀ (g : CountGridKind) (T : CountTower), T.IsRegular g φ n L 𝒞 →
      ∀ i, InBox σ 𝒜 (T.formal.poly i) ∧ |T.formal.α i| + |T.formal.ζ i| ≤ K := by
    intro g T ⟨h1, h2, h3, h4⟩
    have step : ∀ i, InBox σ 𝒜 (T.formal.poly i) → InBox σ 𝒜 (T.formal.poly (i + 1)) ∧
        |T.formal.α i| + |T.formal.ζ i| ≤ K := fun i hi => by
      have hs : ℓ₀ ≤ (T.formal.grid i).side ∧ (T.formal.grid i).side ≤ 5 * L := h2 ▸ side g i
      have e := hBox (T.formal.grid i) T.formal.sym hs.1 hs.2 (T.formal.ops i) _ _ _ _
        (h4.adapted i) _ hi
      rw [← h1, ← h4.c₀_eq] at e
      refine ⟨e.1, le_trans ?_ e.2.1⟩
      have a1 := abs_nonneg (T.formal.out i).d₂
      have a2 := abs_nonneg (T.formal.out i).d₄
      change |(T.formal.out i).α| + |(T.formal.out i).ζ| ≤
        |(T.formal.out i).d₂| + |(T.formal.out i).d₄| + |(T.formal.out i).α| + |(T.formal.out i).ζ|
      linarith
    have b : ∀ i, InBox σ 𝒜 (T.formal.poly i) := fun i => by
      induction i with
      | zero => intro p _ S; simpa [FormalTower.poly_zero] using (hσ p).2
      | succ i ih => exact (step i ih).1
    exact fun i => ⟨b i, (step i (b i)).2⟩
  -- one pair with admissible symmetries
  have main : ∀ (g h : CountGridKind) (T U : CountTower),
      T.IsRegular g φ n L 𝒞 → U.IsRegular h φ n L 𝒞 →
      (g.sym = h.sym ∨ g.sym = Finset.univ ∧ h.sym = turnCodes) →
      (∀ i, 0 < i → T.DiffLe U (ordinaryGrid φ L) i a (C * ρ ^ i)) →
      (∀ i, 0 < i → InBox σ (fun _ => C' * ρ' ^ i) (T.formal.poly i - U.formal.poly i)) ∧
      ∀ i, |T.formal.α i - U.formal.α i| + |T.formal.ζ i - U.formal.ζ i| ≤ C' * ρ' ^ i := by
    intro g h T U hT hU hsym hd
    let t : ℕ → ℝ := fun i => Real.exp a * (C * ρ ^ i)
    let E : ℕ → Fin 5 → ℝ := fun i => Nat.rec (fun _ => 2 * S𝒜) (fun i N j =>
      N j / 2 + K * (t i + ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => k < j), N k)) i
    have hE0 : ∀ i j, 0 ≤ E i j := fun i => by
      induction i with
      | zero => intro j; change 0 ≤ 2 * S𝒜; positivity
      | succ i ih =>
        intro j
        change 0 ≤ E i j / 2 + K * (t i + ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => k < j), E i k)
        have h1 := ih j
        have h2 : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => k < j), E i k :=
          Finset.sum_nonneg fun k _ => ih k
        have h3 : 0 ≤ t i := by simp only [t]; positivity
        positivity
    have hE := hDecay E hE0 (fun j => le_rfl) fun i j => by
      have h2 : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => k < j), E i k :=
        Finset.sum_nonneg fun k _ => hE0 i k
      have h3 : 0 ≤ ρ ^ i := by positivity
      change E i j / 2 + K * (Real.exp a * (C * ρ ^ i) + _) ≤ _
      have h4 : 0 ≤ K * ρ ^ i := by positivity
      have h5 : 0 ≤ K * (Real.exp a * C) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => k < j), E i k := by positivity
      simp only [A]
      nlinarith
    -- the ordinary step from level `i + 1`
    have ops : ∀ (g : CountGridKind) (T : CountTower), T.IsRegular g φ n L 𝒞 → ∀ i,
        T.formal.grid (i + 1) = ordinaryGrid φ L ∧
        (T.formal.ops (i + 1)).avg = (ordinaryGrid φ L).avg ∧
        (T.formal.ops (i + 1)).root = edgeKer (T.root (i + 1)) ∧
        (T.formal.ops (i + 1)).root' = edgeKer (T.root (i + 2)) := by
      intro g T hT i
      have e : T.formal.grid (i + 1) = ordinaryGrid φ L := by rw [hT.2.1]; rfl
      obtain ⟨-, -, s3, s4, s5⟩ := (hT.2.2.2.adapted (i + 1)).regular.step
      exact ⟨e, by rw [s3, e], s4, s5⟩
    have step : ∀ i, InBox σ (fun p => E i (polyIndex p))
        (T.formal.poly (i + 1) - U.formal.poly (i + 1)) →
        InBox σ (fun p => E (i + 1) (polyIndex p))
          (T.formal.poly (i + 2) - U.formal.poly (i + 2)) ∧
        |T.formal.α (i + 1) - U.formal.α (i + 1)| + |T.formal.ζ (i + 1) - U.formal.ζ (i + 1)| ≤
          K * (t i + ∑ k, E i k) := by
      intro i hi
      obtain ⟨gT, oT⟩ := ops g T hT i
      obtain ⟨gU, oU⟩ := ops h U hU i
      obtain ⟨T1, T2, T3, T4⟩ := hT
      obtain ⟨U1, U2, U3, U4⟩ := hU
      have hp1 : ∀ j, ρ ^ (i + j) ≤ ρ ^ i := fun j =>
        pow_le_pow_of_le_one hρ.le hρ1.le (Nat.le_add_right _ _)
      have wk : ∀ j, 0 < j → T.DiffLe U (ordinaryGrid φ L) (i + j) a (C * ρ ^ i) := fun j hj => by
        have d := hd (i + j) (by omega)
        have e := mul_le_mul_of_nonneg_left (hp1 j) hC.le
        exact ⟨formDistLe_mono le_rfl e d.form, edgeCoef_distLe_mono le_rfl e d.root,
          stepOps_distLe_mono le_rfl e d.ops⟩
      have small := (wk 1 one_pos).smallOn hL1 ha.le (wk 2 two_pos) oT oU
      have aT := T4.adapted (i + 1)
      have aU := U4.adapted (i + 1)
      rw [gT, T3] at aT
      rw [gU, U3] at aU
      have b := hBox (ordinaryGrid φ L) g.sym hLℓ (by change L ≤ _; omega) (T.formal.ops (i + 1))
        _ _ _ _ aT _ ((box g T ⟨T1, T2, T3, T4⟩ (i + 1)).1)
      have inv : g.sym = h.sym ∨ (3 ≤ n ∧ g.sym = Finset.univ ∧ h.sym = turnCodes ∧
          (T.formal.poly (i + 1)).IsInvariant Finset.univ) := by
        rcases hsym with hs | ⟨hs, hs'⟩
        · exact .inl hs
        · refine .inr ⟨hn, hs, hs', ?_⟩
          have := formalPoly_isInvariant hSym T4 (fun p => (hσ p).1)
            (fun i => (box g T ⟨T1, T2, T3, T4⟩ i).1) (i + 1)
          rwa [T3, hs] at this
      have c := b.2.2 (U.formal.ops (i + 1)) _ _ _ _ h.sym aU (U.formal.poly (i + 1)) (t i)
        (fun p => E i (polyIndex p)) inv (box h U ⟨U1, U2, U3, U4⟩ (i + 1)).1
        (by simp only [t]; positivity) small hi
      have eT : formalStep (formalInput n 𝒞.c₀ g.sym (ordinaryGrid φ L) (T.formal.ops (i + 1))
          (T.formal.poly (i + 1)) Periods.plane Periods.plane) = T.formal.out (i + 1) := by
        unfold FormalTower.out FormalTower.input; rw [T1, T3, gT, T4.c₀_eq]
      have eU : formalStep (formalInput n 𝒞.c₀ h.sym (ordinaryGrid φ L) (U.formal.ops (i + 1))
          (U.formal.poly (i + 1)) Periods.plane Periods.plane) = U.formal.out (i + 1) := by
        unfold FormalTower.out FormalTower.input; rw [U1, U3, gU, U4.c₀_eq]
      simp only [eT, eU] at c
      refine ⟨fun p hp => ?_, ?_⟩
      · have := c.1 p hp
        rw [polyIndex_sum_lt (E i) p] at this
        exact this
      · have := c.2
        rw [polyIndex_sum (E i)] at this
        exact this
    have diff : ∀ i, InBox σ (fun p => E i (polyIndex p))
        (T.formal.poly (i + 1) - U.formal.poly (i + 1)) := fun i => by
      induction i with
      | zero =>
        intro p hp
        refine familyLe_mono ?_ (familyLe_sub ((box g T hT 1).1 p hp) ((box h U hU 1).1 p hp))
        change _ ≤ 2 * S𝒜
        linarith [h𝒜 p hp]
      | succ i ih => exact (step i ih).1
    have key : ∀ i, D * ρ' ^ i ≤ C' * ρ' ^ (i + 1) := fun i => by
      rw [pow_succ, ← mul_assoc, mul_right_comm, ← hD']
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ K * (Real.exp a * C + 5 * D) := by positivity
      linarith
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact fun p hp => familyLe_mono ((hE i _).trans (key i)) (diff i p hp)
    · cases i with
      | zero =>
        have h1 := (box g T hT 0).2
        have h2 := (box h U hU 0).2
        have h3 := abs_sub (T.formal.α 0) (U.formal.α 0)
        have h4 := abs_sub (T.formal.ζ 0) (U.formal.ζ 0)
        have h5 : 2 * K ≤ C' * 1 := by
          have : C' * ρ' ≤ C' * 1 := mul_le_mul_of_nonneg_left hρ'1.le hC'0.le
          have : 0 ≤ K * (Real.exp a * C + 5 * D) := by positivity
          linarith
        rw [pow_zero]; linarith
      | succ i =>
        refine (step i (diff i)).2.trans ?_
        have h1 : ∑ k, E i k ≤ 5 * (D * ρ' ^ i) := by
          refine (Finset.sum_le_sum fun k _ => hE i k).trans ?_
          simp
        have h2 : t i ≤ Real.exp a * C * ρ' ^ i := by
          simp only [t]; rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρρ'.le i) (by positivity)
        have h3 : K * (t i + ∑ k, E i k) ≤ K * (Real.exp a * C + 5 * D) * ρ' ^ i := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hK.le
        refine h3.trans ?_
        rw [pow_succ, ← mul_assoc, mul_right_comm C', ← hD']
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ'0.le _)
  have reverseSymm (g h : CountGridKind)
      (hs : ¬ (g.sym = h.sym ∨ g.sym = Finset.univ ∧ h.sym = turnCodes)) :
      h.sym = g.sym ∨ h.sym = Finset.univ ∧ g.sym = turnCodes := by
    cases g <;> cases h <;> simp [CountGridKind.sym] at hs ⊢
  intro g h T U hT hU hd
  have hKC : K ≤ C' := by
    have : C' * ρ' ≤ C' * 1 := mul_le_mul_of_nonneg_left hρ'1.le hC'0.le
    have : 0 ≤ K * (Real.exp a * C + 5 * D) := by positivity
    linarith
  refine ⟨fun i => ⟨(box g T hT i).1, (box h U hU i).1, (box g T hT i).2.trans hKC⟩, ?_⟩
  by_cases hs : g.sym = h.sym ∨ g.sym = Finset.univ ∧ h.sym = turnCodes
  · exact main g h T U hT hU hs hd
  · obtain ⟨m1, m2⟩ := main h g U T hU hT (reverseSymm g h hs)
      fun i hi => (hd i hi).symm
    exact ⟨fun i hi p hp => familyLe_neg (m1 i hi p hp), fun i => by
      rw [abs_sub_comm (T.formal.α i), abs_sub_comm (T.formal.ζ i)]; exact m2 i⟩

end SigmaModel
