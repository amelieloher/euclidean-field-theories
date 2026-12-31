module

public import SigmaModel.Proofs.Screen.PairScore.Geometry
public import SigmaModel.Proofs.Cluster.Profile.Differentiation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Coordinate lifts for the annular profiles and their close translates, L5867 and L5956. -/

public section

namespace SigmaModel.ScreenPairScore

open Bg PathGeometry

variable {t w : ℕ}

/-- Each nonzero period permits an unambiguous chart throughout the support of the profiles. -/
theorem periods_of_margin {S : ℕ} (hb : IsScreenBox t w S)
    (a y : Site t w) {v : ℝ}
    (hm : ∀ x ∉ square a S, 4 * v + 10 ≤ siteDist y x) :
    (t = 0 ∨ 8 * v + 20 ≤ t) ∧ (w = 0 ∨ 8 * v + 20 ≤ w) := by
  constructor
  · rcases hb.2.1 with rfl | ht
    · exact Or.inl rfl
    right
    let : NeZero t := ⟨by omega⟩
    let x : Site t w := (a.1 + (S : ZMod t), y.2)
    have hx : x ∉ square a S := by
      intro hx
      obtain ⟨ij, hij, he⟩ := Finset.mem_image.mp hx
      rcases ij with ⟨i,j⟩
      simp only [Finset.mem_product, Finset.mem_range] at hij
      have h := congrArg (fun z : Site t w => (z.1 - a.1).val) he
      have hi : i < t := by omega
      have hS : S < t := by omega
      simp [x, ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hS] at h
      omega
    have hd : siteDist y x ≤ t / 2 := by
      unfold siteDist
      simp only [x, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero]
      exact ZMod.natAbs_valMinAbs_le _
    have h1 := hm x hx
    have h2 : (siteDist y x : ℝ) * 2 ≤ t := by
      exact_mod_cast (show siteDist y x * 2 ≤ t by omega)
    linarith
  · rcases hb.2.2 with rfl | hw
    · exact Or.inl rfl
    right
    let : NeZero w := ⟨by omega⟩
    let x : Site t w := (y.1, a.2 + (S : ZMod w))
    have hx : x ∉ square a S := by
      intro hx
      obtain ⟨ij, hij, he⟩ := Finset.mem_image.mp hx
      rcases ij with ⟨i,j⟩
      simp only [Finset.mem_product, Finset.mem_range] at hij
      have h := congrArg (fun z : Site t w => (z.2 - a.2).val) he
      have hj : j < w := by omega
      have hS : S < w := by omega
      simp [x, ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hS] at h
      omega
    have hd : siteDist y x ≤ w / 2 := by
      unfold siteDist
      simp only [x, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, zero_add]
      exact ZMod.natAbs_valMinAbs_le _
    have h1 := hm x hx
    have h2 : (siteDist y x : ℝ) * 2 ≤ w := by
      exact_mod_cast (show siteDist y x * 2 ≤ w by omega)
    linarith

/-- Euclidean image of an integer displacement. -/
@[expose] def liftVec (p : Lattice) : Amb 2 := WithLp.toLp 2 (fun i => (p i : ℝ))

theorem liftVec_add (p q : Lattice) : liftVec (p + q) = liftVec p + liftVec q := by
  ext i
  simp [liftVec]

theorem liftVec_sub (p q : Lattice) : liftVec (p - q) = liftVec p - liftVec q := by
  ext i
  simp [liftVec]

theorem profileAt_eq (F : Amb 2 → ℝ) (y x : Site t w) :
    screenProfileAt F y x = F (liftVec (centeredSite (x-y))) := by
  unfold screenProfileAt
  apply congrArg F
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem lift_norm_le (p : Lattice) : ‖liftVec p‖ ≤ (p 0).natAbs + (p 1).natAbs := by
  rw [← Real.sqrt_sq (norm_nonneg (liftVec p)), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · simp only [liftVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Nat.cast_natAbs, Int.cast_abs]
    nlinarith only [mul_nonneg (abs_nonneg (p 0 : ℝ)) (abs_nonneg (p 1 : ℝ)),
      sq_abs (p 0 : ℝ), sq_abs (p 1 : ℝ)]

theorem lift_coord_le (p : Lattice) (i : Fin 2) : ((p i).natAbs : ℝ) ≤ ‖liftVec p‖ := by
  have h := Finset.single_le_sum (f := fun j : Fin 2 => ‖liftVec p j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← EuclideanSpace.norm_sq_eq] at h
  have he : ‖liftVec p i‖ = ((p i).natAbs : ℝ) := by
    simp [liftVec, Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  rw [he] at h
  nlinarith [norm_nonneg (liftVec p), Nat.cast_nonneg (α := ℝ) (p i).natAbs]

theorem lift_norm_ge_dist (y x : Site t w) :
    (siteMaxDist y x : ℝ) ≤ ‖liftVec (centeredSite (x-y))‖ := by
  rw [ScreenRouting.maxDist_comm y x]
  have h₁ := lift_coord_le (centeredSite (x-y)) 0
  have h₂ := lift_coord_le (centeredSite (x-y)) 1
  simpa only [siteMaxDist, Nat.cast_max, max_le_iff, centeredSite, Prod.fst_sub, Prod.snd_sub,
    Matrix.cons_val_zero, Matrix.cons_val_one] using And.intro h₁ h₂

theorem centered_coord_max (y x : Site t w) (i : Fin 2) :
    (centeredSite (x-y) i).natAbs ≤ siteMaxDist y x := by
  rw [ScreenRouting.maxDist_comm y x]
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem lift_norm_le_max (y x : Site t w) :
    ‖liftVec (centeredSite (x-y))‖ ≤ 2 * (siteMaxDist y x : ℝ) := by
  have h₁ := centered_coord_max y x 0
  have h₂ := centered_coord_max y x 1
  refine (lift_norm_le _).trans ?_
  exact_mod_cast (show (centeredSite (x-y) 0).natAbs +
    (centeredSite (x-y) 1).natAbs ≤ 2 * siteMaxDist y x by omega)

theorem lift_norm_le_dist (y x : Site t w) :
    ‖liftVec (centeredSite (x-y))‖ ≤ siteDist y x := by
  rw [dist_centered]
  exact_mod_cast lift_norm_le (centeredSite (x-y))

private theorem reduce_add (p q : Lattice) :
    reduceSite t w (p + q) = reduceSite t w p + reduceSite t w q := by
  ext <;> simp [reduceSite]

private theorem reduce_sub (p q : Lattice) :
    reduceSite t w (p - q) = reduceSite t w p - reduceSite t w q := by
  ext <;> simp [reduceSite]

/-- Near the support of the profile the four points of a mixed difference
are represented by the same integer chart. -/
theorem profile_chart {v : ℝ} (hv : 2 ≤ v)
    (ht : t = 0 ∨ 8*v+20 ≤ t) (hw : w = 0 ∨ 8*v+20 ≤ w)
    (y z x x' : Site t w) (hx : (siteMaxDist y x : ℝ) ≤ 3*v)
    (he : siteDist x x' ≤ 1)
    (ha : ‖liftVec (centeredSite (z-y))‖ ≤ v/2) :
    let p := centeredSite (x-y)
    let a := centeredSite (z-y)
    let e := centeredSite (x'-x)
    centeredSite (x'-y) = p+e ∧ centeredSite (x-z) = p-a ∧
      centeredSite (x'-z) = p+e-a := by
  intro p a e
  have hp (i : Fin 2) : ((p i).natAbs : ℝ) ≤ 3*v :=
    (by exact_mod_cast centered_coord_max y x i : ((p i).natAbs : ℝ) ≤ siteMaxDist y x) |>.trans hx
  have hd (i : Fin 2) : ((e i).natAbs : ℝ) ≤ 1 := by
    exact_mod_cast (centered_coord_small x x' 1 he i)
  have ha' (i : Fin 2) : ((a i).natAbs : ℝ) ≤ v/2 := (lift_coord_le a i).trans ha
  have h (q : Lattice) (hq : ∀ i, ((q i).natAbs : ℝ) ≤ 3*v+1+v/2) :
      centeredSite (reduceSite t w q) = q := by
    apply centered_reduce_small
    · rcases ht with ht | ht
      · exact Or.inl ht
      · right
        exact_mod_cast (show (2 : ℝ) * (q 0).natAbs < t by linarith [hq 0])
    · rcases hw with hw | hw
      · exact Or.inl hw
      · right
        exact_mod_cast (show (2 : ℝ) * (q 1).natAbs < w by linarith [hq 1])
  have hpe (i : Fin 2) : (((p+e) i).natAbs : ℝ) ≤ 3*v+1 := by
    have h' := Int.natAbs_add_le (p i) (e i)
    change ((p i + e i).natAbs : ℝ) ≤ _
    have h'' : ((p i + e i).natAbs : ℝ) ≤ (p i).natAbs + (e i).natAbs := by exact_mod_cast h'
    linarith [hp i, hd i]
  have hpa (i : Fin 2) : (((p-a) i).natAbs : ℝ) ≤ 3*v+1+v/2 := by
    have h' := Int.natAbs_sub_le (p i) (a i)
    change ((p i - a i).natAbs : ℝ) ≤ _
    have h'' : ((p i - a i).natAbs : ℝ) ≤ (p i).natAbs + (a i).natAbs := by exact_mod_cast h'
    linarith [hp i, ha' i]
  have hpea (i : Fin 2) : (((p+e-a) i).natAbs : ℝ) ≤ 3*v+1+v/2 := by
    have h' := Int.natAbs_sub_le ((p+e) i) (a i)
    change (((p+e) i - a i).natAbs : ℝ) ≤ _
    have h'' : (((p+e) i - a i).natAbs : ℝ) ≤ ((p+e) i).natAbs + (a i).natAbs := by
      exact_mod_cast h'
    linarith [hpe i, ha' i]
  have ep : reduceSite t w p = x-y := reduce_centered _
  have ee : reduceSite t w e = x'-x := reduce_centered _
  have ea : reduceSite t w a = z-y := reduce_centered _
  have h1 := h (p+e) (fun i => (hpe i).trans (by linarith))
  rw [reduce_add, ep, ee, show x-y+(x'-x) = x'-y by abel] at h1
  have h2 := h (p-a) hpa
  rw [reduce_sub, ep, ea, show x-y-(z-y) = x-z by abel] at h2
  have h3 := h (p+e-a) hpea
  rw [reduce_sub, reduce_add, ep, ee, ea, show x-y+(x'-x)-(z-y) = x'-z by abel] at h3
  exact ⟨h1,h2,h3⟩

end SigmaModel.ScreenPairScore

