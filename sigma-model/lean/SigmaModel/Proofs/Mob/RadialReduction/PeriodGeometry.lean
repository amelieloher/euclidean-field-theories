module

public import SigmaModel.Proofs.Spin.Means.Geometry
public import SigmaModel.Defs.Mob.Geometry

/-!
# Period geometry for the translates
L5227–L5231. Translates indexed by distinct final cells remain distinct at
earlier levels. Separation of lifted supports can be read on the actual period.
-/

public section

namespace SigmaModel.MobRadialReduction

open scoped Matrix

/-- A subset of an ordinary cell has injective period labels at its fine level.
This is the cell counting argument used in SpinMeanProof. -/
theorem cell_projection_injective {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {j : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) j)
    {k m : ℕ} (hm : k + m ≤ j) (Y : Lattice) :
    Set.InjOn (X.per k).proj (spinDescendants (L ^ m) Y none) := by
  classical
  intro x hx z hz he
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
  let cellPoint := fun w : Fin 2 → Fin (L^m) => fun i => (L^m:ℕ)*Y i+(w i:ℕ)
  change (X.per k).proj (cellPoint u) = (X.per k).proj (cellPoint v) at he
  have hker : (X.per k).proj (cellPoint u-cellPoint v) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨w,_,hw⟩ := (LiftBandFine.coarse_pow φ L X hX k m hm _).mp hker
  apply congrArg cellPoint
  funext a
  apply Fin.ext
  have ha := congrFun hw a
  simp only [Pi.sub_apply,DriftSchur.ordinaryMat_apply,cellPoint] at ha
  have hd : (0:ℤ) < (L^m:ℕ) := by exact_mod_cast pow_pos hL m
  have hu : (0:ℤ) ≤ (u a:ℕ) := by positivity
  have hv : (0:ℤ) ≤ (v a:ℕ) := by positivity
  have hu' : ((u a:ℕ):ℤ) < (L^m:ℕ) := by exact_mod_cast (u a).isLt
  have hv' : ((v a:ℕ):ℤ) < (L^m:ℕ) := by exact_mod_cast (v a).isLt
  have he' : ((u a:ℕ):ℤ) = (v a:ℕ)+(L^m:ℕ)*w a := by linarith
  have hdiv := congrArg (fun t : ℤ => t/(L^m:ℕ)) he'
  rw [Int.add_mul_ediv_left _ _ hd.ne',
    Int.ediv_eq_zero_of_lt_abs hu (by rwa [abs_of_pos hd]),
    Int.ediv_eq_zero_of_lt_abs hv (by rwa [abs_of_pos hd]),zero_add] at hdiv
  rw [show w a = 0 from hdiv.symm,mul_zero,add_zero] at he'
  exact_mod_cast he'

/-- Multiplication by the fine-to-cell dilation gives distinct fine period
translations for different cell labels in the coarse averaging square. -/
theorem scaled_cell_projection_injective {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {k : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) k)
    {u j : ℕ} (huj : u ≤ j) (hjk : j ≤ k) (Y : Lattice) :
    Set.InjOn (fun a : Lattice =>
      (X.per u).proj ((ordinaryGrid φ (L^(j-u))).mat *ᵥ a))
      (spinDescendants (L^(k-j)) Y none) := by
  intro x hx y hy hxy
  change (X.per u).proj ((ordinaryGrid φ (L^(j-u))).mat *ᵥ x) =
    (X.per u).proj ((ordinaryGrid φ (L^(j-u))).mat *ᵥ y) at hxy
  have hcompat : u+(j-u) ≤ k := by omega
  have hz : (X.per u).proj ((ordinaryGrid φ (L^(j-u))).mat *ᵥ (x-y)) = 0 := by
    rw [Matrix.mulVec_sub,map_sub,hxy,sub_self]
  obtain ⟨z,hz,hz'⟩ := (LiftBandFine.coarse_pow φ L X hX u (j-u) hcompat _).mp hz
  have hd : (0:ℤ) < (L^(j-u):ℕ) := by exact_mod_cast pow_pos hL _
  have hxy' : x-y = z := by
    funext i
    have h := congrFun hz' i
    simp only [DriftSchur.ordinaryMat_apply] at h
    exact mul_left_cancel₀ hd.ne' h
  have hcoarse : (X.per j).proj x = (X.per j).proj y := by
    have hzz : (X.per (u+(j-u))).proj (x-y) = 0 := by rw [hxy']; exact hz
    rw [show u+(j-u) = j by omega,map_sub,sub_eq_zero] at hzz
    exact hzz
  exact cell_projection_injective hL hX (by omega) Y hx hy hcoarse

/-- A sufficiently small lifted window embeds into the fine period, using
only compatibility with a later ordinary grid. -/
theorem window_projection_injective {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {k : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) k)
    {u R : ℕ} (hu : u ≤ k) (hR : 2*R < L^(k-u)) (o : Lattice) :
    Set.InjOn (X.per u).proj (spinWindow o R) := by
  intro x hx y hy hxy
  have hz : (X.per u).proj (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  obtain ⟨w,_,hw⟩ := (LiftBandFine.coarse_pow φ L X hX u (k-u) (by omega) _).mp hz
  change x ∈ spinWindow o R at hx
  change y ∈ spinWindow o R at hy
  simp only [spinWindow,Fintype.mem_piFinset,Finset.mem_Icc] at hx hy
  funext i
  have he := congrFun hw i
  rw [Pi.sub_apply,DriftSchur.ordinaryMat_apply] at he
  obtain ⟨hx₁,hx₂⟩ := hx i
  obtain ⟨hy₁,hy₂⟩ := hy i
  have hR' : (2:ℤ)*R < (L^(k-u):ℕ) := by exact_mod_cast hR
  have hw₀ : w i = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hh := mul_le_mul_of_nonneg_left (show w i ≤ -1 by omega)
        (by positivity : 0 ≤ ((L^(k-u):ℕ):ℤ))
      rw [mul_neg_one] at hh
      omega
    · have hh := mul_le_mul_of_nonneg_left (show 1 ≤ w i by omega)
        (by positivity : 0 ≤ ((L^(k-u):ℕ):ℤ))
      omega
  rw [hw₀,mul_zero] at he
  exact sub_eq_zero.mp he

open Classical in
/-- L5227–L5231 for a fixed lifted support translated into every cell of the
averaging square. Repeated or wrapped labels only reduce the cardinality. -/
theorem cell_support_count {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {k : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) k)
    {u j : ℕ} (huj : u ≤ j) (hjk : j ≤ k) (Y : Lattice) (R : Finset Lattice) :
    let s := spinDescendants (L^(k-j)) Y none
    let S := fun a => R.image (fun x =>
      (X.per u).proj ((ordinaryGrid φ (L^(j-u))).mat *ᵥ a+x))
    ∑ y : X.Grp u, ((s.filter fun a => y ∈ S a).card : ℝ)^2 ≤
      (s.card : ℝ)*(R.card : ℝ)^2 := by
  classical
  intro s S
  have hinj := scaled_cell_projection_injective hL hX huj hjk Y
  have hcount (y : X.Grp u) : (s.filter fun a => y ∈ S a).card ≤ R.card := by
    refine (Finset.card_le_card_of_injOn
      (fun a => y-(X.per u).proj ((ordinaryGrid φ (L^(j-u))).mat *ᵥ a))
      (t := R.image (X.per u).proj) ?_ ?_).trans Finset.card_image_le
    · intro a ha
      obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).2
      refine Finset.mem_image.mpr ⟨x,hx,?_⟩
      change (X.per u).proj x = y-(X.per u).proj ((ordinaryGrid φ (L^(j-u))).mat *ᵥ a)
      rw [← hxe,map_add,add_sub_cancel_left]
    · intro a ha b hb he
      exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        (sub_right_injective he)
  have hsum : ∑ y : X.Grp u, ((s.filter fun a => y ∈ S a).card : ℝ) ≤
      (s.card : ℝ)*(R.card : ℝ) := by
    simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [Finset.sum_comm]
    calc
      _ = ∑ a ∈ s, ((S a).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ _ ∈ s, (R.card : ℝ) := by
        exact Finset.sum_le_sum fun a _ => by exact_mod_cast Finset.card_image_le
      _ = _ := by simp
  calc
    _ ≤ ∑ y : X.Grp u, (R.card : ℝ)*((s.filter fun a => y ∈ S a).card : ℝ) := by
      apply Finset.sum_le_sum
      intro y _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y) (by positivity)
    _ ≤ (R.card : ℝ)*((s.card : ℝ)*(R.card : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end SigmaModel.MobRadialReduction
