module

public import SigmaModel.Proofs.Cost.FixedRotation.Arrays
public import SigmaModel.Proofs.Cost.LiftOne.Support
public import SigmaModel.Proofs.Cost.PathLength.Geometry

/-! Support of each copy defect and its projections, L4958–L4961. -/

public section

open scoped Matrix
namespace SigmaModel.CostFixedRotation

open CostLiftOne CostPathLength
variable {L J n : ℕ} [NeZero L] {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "g" => fun _ => ordinaryGrid φ L
local notation "G" => Site (t 0) (t 0)
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n

omit [NeZero L] in
theorem copyAt_owner (hL : 0 < L) (hc : (X).IsCompatible g J)
    {i k : ℕ} (hi : i ≤ k) (hk : k ≤ J) (F : LiftLabel ((X).Grp k) n → ℝ)
    (x : G) (τ : Bg.RotPlane n) :
    copyAt g k F i (owner (φ := φ) (L := L) i x,τ) =
      F (owner (φ := φ) (L := L) k x,τ) := by
  obtain ⟨m,rfl⟩ : ∃ m, k = i+m := ⟨k-i, by omega⟩
  rw [copyAt_depth]
  have he := ancestorAt_add hL hc i m hk x
  exact congrArg (fun y => F (y,τ)) he.symm

theorem copyDefect_support (hL : 0 < L) (hc : (X).IsCompatible g J)
    {i k : ℕ} (hi : i < k) (hk : k ≤ J)
    (D : ℕ → LiftStepData n L) (F : FutureArray X n J k)
    (c : ℝ) (hc₀ : 0 ≤ c)
    (hker : ∀ (q : Ξ) a b, (X).liftHistoryStep D q i a b ≠ 0 →
      (X).liftParentDist (g i) i a.1 b.1 ≤ c)
    (q : Ξ) (a : LiftLabel ((X).Grp i) n) (x : G)
    (hx : owner (φ := φ) (L := L) i x = a.1)
    (ha : copyDefect D g k (fun a q => F.coeff q a) i q a ≠ 0) :
    ∃ y : G, ∃ τ : Bg.RotPlane n,
      F.coeff q (owner (φ := φ) (L := L) k y, τ) ≠ 0 ∧
      ((X).per 0).dist x y ≤ (L : ℝ)^i * (L+c) := by
  classical
  by_cases hb : copyAt g k (F.coeff q) i a = 0
  · have hsum : ((X).liftHistoryStep D q i *ᵥ copyAt g k (F.coeff q) (i+1)) a ≠ 0 := by
      intro hz
      apply ha
      simp [copyDefect, hb, hz]
    simp only [Matrix.mulVec, dotProduct] at hsum
    obtain ⟨b, _, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hkb := (mul_ne_zero_iff.mp hb').1
    have hFb := (mul_ne_zero_iff.mp hb').2
    have hd := Tools.blockOf_dist_le_parentDist X (g i) i
      (ordinaryGrid_isLawful φ hL) (hc _ (by omega)) a.1 a.1 b.1
    have hz : ((X).per i).dist a.1 a.1 = 0 := le_antisymm
      ((ObsTorus.dist_le _ (z := 0) (by simp)).trans_eq (by simp [euclNorm]))
      (ObsEnergy.dist_nonneg _ _ _)
    rw [hz, zero_div, add_zero] at hd
    obtain ⟨y, hy, hxy⟩ := owner_shift hL hc (show i+1 ≤ J by omega) x b.1
    rw [owner_succ hL hc (by omega), hx] at hxy
    have hside : ((g i).side : ℝ) = L := by simp [ordinaryGrid]
    rw [hside] at hd
    have hv : copyAt g k (F.coeff q) (i+1) b =
        F.coeff q (owner (φ := φ) (L := L) k y, b.2) := by
      rw [← copyAt_owner hL hc (show i+1 ≤ k by omega) hk (F.coeff q) y b.2, hy]
    refine ⟨y,b.2,hv ▸ hFb, hxy.trans ?_⟩
    calc
      _ ≤ (L : ℝ)^(i+1) * (1 + (X).liftParentDist (g i) i a.1 b.1 / L) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := by
        rw [pow_succ]
        have hn : 0 < (L : ℝ) := by exact_mod_cast hL
        have h := hker q a b hkb
        field_simp
        gcongr
  · refine ⟨x,a.2,?_, ?_⟩
    · rw [← copyAt_owner hL hc hi.le hk (F.coeff q) x a.2, hx]
      exact hb
    · have hzero : ((X).per 0).dist x x ≤ 0 :=
        (ObsTorus.dist_le _ (z := 0) (by simp)).trans_eq (by simp [euclNorm])
      exact hzero.trans (by positivity)

theorem projection_support {i : ℕ} (F : FutureArray X n J i) (hi : i ≤ J)
    (q : Ξ) (a : LiftLabel ((X).Grp i) n)
    (hz : ∀ τ, F.coeff q (a.1,τ) = 0) :
    (F.vertical hi).coeff q a = 0 ∧ (F.horizontal hi).coeff q a = 0 := by
  have h : liftGenerator (F.coeff q) a.1 = 0 := by
    unfold liftGenerator
    apply Finset.sum_eq_zero
    intro τ _
    rw [hz τ]
    exact zero_smul ℝ (Bg.planeGenerator τ)
  have hm : Bg.spinMatrix (0 : Amb n →L[ℝ] Amb n) = 0 := by
    ext r s
    simp [Bg.spinMatrix]
  have hv : (F.vertical hi).coeff q a = 0 := by
    simp [FutureArray.vertical, pinVertical, h, hm, FormCalc.verticalPart,
      FormCalc.horizontalPart]
  exact ⟨hv, by
    change F.coeff q a - (F.vertical hi).coeff q a = 0
    rw [hv, sub_zero]
    exact hz a.2⟩

@[expose] noncomputable def FutureArray.sites {i : ℕ} (F : FutureArray X n J i) : Set ((X).Grp i) :=
  {x | ∃ q : Ξ, ∃ τ : Bg.RotPlane n, F.coeff q (x,τ) ≠ 0}

theorem FutureArray.vanish_off {i : ℕ} (F : FutureArray X n J i) (q : Ξ)
    (a : LiftLabel ((X).Grp i) n) (ha : a.1 ∉ F.sites) :
    F.coeff q a = 0 := by
  by_contra! h
  exact ha ⟨q,a.2,h⟩

/-- The defect's enlarged microscopic support lies in the smaller collar. -/
theorem defect_collar (hL : 0 < L) (hc : (X).IsCompatible g J)
    {i k : ℕ} (hi : i < k) (hk : k ≤ J)
    (D : ℕ → LiftStepData n L) (F : FutureArray X n J k)
    (hs : LiftSmoothKernel ((D i).kernel X i))
    (c : ℝ) (hc₀ : 0 ≤ c)
    (hker : ∀ (q : Ξ) a b, (X).liftHistoryStep D q i a b ≠ 0 →
      (X).liftParentDist (g i) i a.1 b.1 ≤ c)
    (a : G) (S w v : ℕ)
    (hF : (X).pinDescendants g k F.sites ⊆
      (square (a+((w : ZMod (t 0)), (w : ZMod (t 0)))) (S-2*w) : Set G))
    (hroom : (L : ℝ)^i * (L+c) + v ≤ w) :
    let A := F.defect D g hk hi hs
    (X).pinDescendants g i A.sites ⊆
      (square (a+((v : ZMod (t 0)), (v : ZMod (t 0)))) (S-2*v) : Set G) := by
  intro A x hx
  change owner (φ := φ) (L := L) i x ∈ A.sites at hx
  obtain ⟨q,τ,hq⟩ := hx
  rw [FutureArray.defect_eq] at hq
  obtain ⟨y,τ',hy,hxy⟩ := copyDefect_support hL hc hi hk D F c hc₀ hker q
    (owner (φ := φ) (L := L) i x,τ) x rfl hq
  have hy' : y ∈ (X).pinDescendants g k F.sites := ⟨q,τ',hy⟩
  apply square_collar a x y (hF hy')
  rw [ObsEnergy.dist_symm]
  linarith only [hroom,hxy]

theorem projection_sites_subset {i : ℕ} (F : FutureArray X n J i) (hi : i ≤ J) :
    (F.vertical hi).sites ⊆ F.sites ∧ (F.horizontal hi).sites ⊆ F.sites := by
  constructor
  · rintro x ⟨q,τ,hq⟩
    by_contra! hx
    apply hq
    exact (projection_support F hi q (x,τ) fun τ' => F.vanish_off q (x,τ') hx).1
  · rintro x ⟨q,τ,hq⟩
    by_contra! hx
    apply hq
    exact (projection_support F hi q (x,τ) fun τ' => F.vanish_off q (x,τ') hx).2

omit [NeZero L] in
theorem copyAt_norm_le {i k : ℕ} (hi : i ≤ k) (A : LiftLabel ((X).Grp k) n → ℝ)
    (M : ℝ) (hA : ∀ x, ‖liftAtSite A x‖ ≤ M) (x : (X).Grp i) :
    ‖liftAtSite (copyAt g k A i) x‖ ≤ M := by
  let y := cast (congrArg (X).Grp (Nat.add_sub_of_le hi))
    ((X).liftAncestor g i (k-i) x)
  have he : liftAtSite (copyAt g k A i) x = liftAtSite A y := by
    apply WithLp.ofLp_injective 2
    funext τ
    simp [liftAtSite, copyAt, hi, y]
  rw [he]
  exact hA y

/-- The uniform sitewise bound for a defect before splitting the projections. -/
theorem defect_bound (hL : 0 < L) (hc : (X).IsCompatible g J)
    {i k : ℕ} (hi : i < k) (hk : k ≤ J)
    (D : ℕ → LiftStepData n L) (F : FutureArray X n J k)
    (ρ H M : ℝ) (hM : 0 ≤ M)
    (hU : LiftStepMajorized X (g i) i ((D i).kernel X i) ρ H)
    (hF : ∀ q x, ‖liftAtSite (F.coeff q) x‖ ≤ M)
    (q : Ξ) (x : (X).Grp i) :
    ‖liftAtSite (copyDefect D g k (fun a q => F.coeff q a) i q) x‖ ≤ 2*H*M := by
  let A := copyAt g k (F.coeff q) (i+1)
  have hA (y : (X).Grp (i+1)) : ‖liftAtSite A y‖ ≤ M :=
    copyAt_norm_le (by omega) _ M (hF q) _
  let j : Fin J := ⟨i, by omega⟩
  obtain ⟨J', W, _, hw, _, hW, _, _, hBound⟩ := hU
  have hpoint := (hBound (q j.castSucc) (q j.succ) A).2 x
  have hparent : (X).liftAncestor g i 1 x = ((X).per i).blockOf (g i) ((X).per (i+1)) x := by
    rw [Tools.liftAncestor_succ X g i 0 (ordinaryGrid_isLawful φ hL) (hc _ (by omega))]
    simp [TorusChain.liftAncestor, ancestor, Periods.proj_lift]
  have hcopy : liftAtSite (copyAt g k (F.coeff q) i) x =
      liftAtSite A ((X).per i |>.blockOf (g i) ((X).per (i+1)) x) := by
    obtain ⟨h,rfl⟩ : ∃ h, k = i+1+h := ⟨k-i-1, by omega⟩
    apply WithLp.ofLp_injective 2
    funext τ
    change copyAt g (i+1+h) (F.coeff q) i (x,τ) =
      copyAt g (i+1+h) (F.coeff q) (i+1) (((X).per i).blockOf (g i) _ x,τ)
    rw [copyAt_parent hL hc g rfl i h hk, hparent]
  have hdef : liftAtSite (copyDefect D g k (fun a q => F.coeff q a) i q) x =
      liftAtSite A (((X).per i).blockOf (g i) ((X).per (i+1)) x) -
      liftAtSite ((D i).kernel X i (q j.castSucc) (q j.succ) *ᵥ A) x := by
    unfold copyDefect
    rw [TorusChain.liftHistoryStep, dite_eq_left (show i < J by omega)]
    rw [← hcopy]
    rfl
  rw [hdef, norm_sub_rev]
  refine hpoint.trans ?_
  calc
    _ ≤ ∑ e, W x e * (2*M) := by
      apply Finset.sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (hw _ _)
      change ‖liftAtSite A (e.1+((X).per (i+1)).step e.2) - liftAtSite A e.1‖ ≤ _
      exact (norm_sub_le _ _).trans (by linarith [hA (e.1+((X).per (i+1)).step e.2), hA e.1])
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      calc
        _ ≤ H * (2*M) := mul_le_mul_of_nonneg_right (hW x) (by positivity)
        _ = _ := by ring

end SigmaModel.CostFixedRotation

