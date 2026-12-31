module

public import YMFlow.M2.Proofs.CritCoeff.Inst.TMain
public import YMFlow.M2.Proofs.CritCoeff.Lat.Cov
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym02
import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Torus.Torus10

/-!
# The coarse cells, and the covering of the tori by `ℤ⁴`

* a fine link read by `q` at the coarse link `f` (at the link `lk1`) is in the cell of `f`;
* `covT`: the pair of lattices on `ℤ⁴` covers the pair of tori;
* points with the same projection are far apart (`pdist_proj_far`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {Lc Lf : ℕ+}

theorem pdP_int : Lib.Resolvent.PDist fun x y : Pt ℤ => (pdist x y : ℝ) where
  nonneg _ _ := Nat.cast_nonneg _
  self x := by exact_mod_cast Lib.LatticeSym.pdist_self' x
  symm x y := by exact_mod_cast Lib.LatticeSym.pdist_comm' x y
  tri x y z := by exact_mod_cast Lib.LatticeSym.pdist_triangle x y z

theorem pdP_torus (L : ℕ+) : Lib.Resolvent.PDist fun x y : Pt (Torus L) => (pdist x y : ℝ) where
  nonneg _ _ := Nat.cast_nonneg _
  self x := by exact_mod_cast Lib.LatticeSym.pdist_self x
  symm x y := by exact_mod_cast Lib.LatticeSym.pdist_comm x y
  tri x y z := by exact_mod_cast Lib.LatticeSym.pdist_triangle_Realise x y z

/-! ## Cells -/

theorem cell_rdQ_Z (f : Link ℤ) : cellZ K.b ((Lib.Critical.LZ K).rdQ f lk1).1 = f.1 := by
  have hb : (K.b : ℤ) ≠ 0 := by exact_mod_cast (Lib.Misc.K_b_pos K).ne'
  funext i
  change ((0 : ℤ) + K.b * f.1 i) / (K.b : ℤ) = f.1 i
  rw [zero_add, Int.mul_ediv_cancel_left _ hb]

theorem cell_rdQ_T (hL : (Lf : ℕ) = K.b * Lc) (f : Link (Torus Lc)) :
    cellT K.b Lc ((Lib.Critical.LT K Lc Lf hL).rdQ f lk1).1 = f.1 := by
  have hb := Lib.Misc.K_b_pos K
  funext i
  have h1 : ((Lib.Critical.LT K Lc Lf hL).rdQ f lk1).1 i = ((K.b * (f.1 i).val : ℕ) : ZMod (Lf : ℕ)) := by
    change (((0 : ℤ) + (K.b : ℤ) * ((f.1 i).val : ℤ) : ℤ) : ZMod (Lf : ℕ)) = _
    push_cast; ring
  have h2 : K.b * (f.1 i).val < (Lf : ℕ) := by
    rw [hL]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hb
  change ((((Lib.Critical.LT K Lc Lf hL).rdQ f lk1).1 i).val / K.b : ℕ) = f.1 i
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2, Nat.mul_div_cancel_left _ hb]
  exact ZMod.natCast_zmod_val _

theorem dist_cell_Z (e₀ e₁ : Link ℤ) : (pdist (cellZ K.b e₀.1) (cellZ K.b e₁.1) : ℝ) ≤ (Lib.Critical.LZ K).d e₀ e₁ := by
  change _ ≤ ((ldist e₀ e₁ : ℕ) : ℝ)
  exact_mod_cast Lib.LatticeSym.pdist_cellZ_le (Lib.Misc.K_b_pos K) e₀.1 e₁.1

theorem dist_coarse_Z (e₀ : Link ℤ) (f : Link ℤ) : (pdist (cellZ K.b e₀.1) f.1 : ℝ) ≤ (Lib.Critical.LZ K).d e₀ ((Lib.Critical.LZ K).rdQ f lk1) := by
  have h1 := dist_cell_Z (K := K) e₀ ((Lib.Critical.LZ K).rdQ f lk1)
  rwa [cell_rdQ_Z] at h1

theorem dist_cell_T (hL : (Lf : ℕ) = K.b * Lc) (e₀ e₁ : Link (Torus Lf)) :
    (pdist (cellT K.b Lc e₀.1) (cellT K.b Lc e₁.1) : ℝ) ≤ (Lib.Critical.LT K Lc Lf hL).d e₀ e₁ := by
  change _ ≤ ((ldist e₀ e₁ : ℕ) : ℝ)
  exact_mod_cast Lib.LatticeSym.pdist_cellT_le hL e₀.1 e₁.1

theorem dist_coarse_T (hL : (Lf : ℕ) = K.b * Lc) (e₀ : Link (Torus Lf)) (f : Link (Torus Lc)) :
    (pdist (cellT K.b Lc e₀.1) f.1 : ℝ) ≤ (Lib.Critical.LT K Lc Lf hL).d e₀ ((Lib.Critical.LT K Lc Lf hL).rdQ f lk1) := by
  have h1 := dist_cell_T hL e₀ ((Lib.Critical.LT K Lc Lf hL).rdQ f lk1)
  rwa [cell_rdQ_T] at h1

/-- Fine distances are at most `b` times the coarse ones, plus `b`. -/
theorem pdist_le_cell {b : ℕ} (hb : 0 < b) (x y : Pt ℤ) : pdist x y ≤ b * pdist (cellZ b x) (cellZ b y) + b := by
  rw [Lib.LatticeSym.pdist_le_iff_CondExp]
  intro i
  have h1 := Lib.LatticeSym.cabs_le_pdist (cellZ b x) (cellZ b y) i
  change (x i / (b : ℤ) - y i / (b : ℤ)).natAbs ≤ _ at h1
  change (x i - y i).natAbs ≤ _
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have e1 := Int.emod_add_mul_ediv (x i) b
  have e2 := Int.emod_add_mul_ediv (y i) b
  have e3 := Int.emod_nonneg (x i) hb'.ne'
  have e4 := Int.emod_lt_of_pos (x i) hb'
  have e5 := Int.emod_nonneg (y i) hb'.ne'
  have e6 := Int.emod_lt_of_pos (y i) hb'
  set P := pdist (cellZ b x) (cellZ b y)
  have h2 : |x i / (b : ℤ) - y i / (b : ℤ)| ≤ (P : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  have h3 : |x i - y i| ≤ (b * P + b : ℤ) := by
    rw [abs_le] at h2 ⊢
    constructor <;> nlinarith
  rw [Int.abs_eq_natAbs] at h3
  exact_mod_cast h3

/-! ## Projections -/

theorem pdist_proj_far {L : ℕ+} {x y : Pt ℤ} (h : proj L x = proj L y) (hne : x ≠ y) : (L : ℕ) ≤ pdist x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine le_trans ?_ (Lib.LatticeSym.cabs_le_pdist x y i)
  have h1 : ((x i : ℤ) : ZMod (L : ℕ)) = (y i : ℤ) := congrFun h i
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm
  change (L : ℕ) ≤ (x i - y i).natAbs
  have h3 := Int.natAbs_dvd_natAbs.2 h2
  rw [Int.natAbs_natCast] at h3
  exact Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 hi)) h3

/-- **`ℤ⁴` covers the tori.** -/
def covT (hL : (Lf : ℕ) = K.b * Lc) : CovL (Lib.Critical.LZ K) (Lib.Critical.LT K Lc Lf hL) where
  pf := projLink Lf
  pc := projLink Lc
  tree e := Lib.Torus.inTree_iff_inTreeT ⟨Lc, hL⟩ e
  exW e₁ e := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨proj Lf x, ?_⟩
      rw [← hx]
      refine Prod.ext (funext fun i => ?_) rfl
      change ((e₁.1 i + ((x i : ZMod (Lf : ℕ)).val : ℤ) : ℤ) : ZMod (Lf : ℕ)) = ((e₁.1 i + x i : ℤ) : ZMod (Lf : ℕ))
      push_cast
      rw [ZMod.natCast_zmod_val]
    · rintro ⟨x', hx'⟩
      have h2 : e₁.2 = e.2 := (congrArg Prod.snd hx' :)
      refine ⟨e.1 - e₁.1, Prod.ext ?_ h2⟩
      change e₁.1 + (e.1 - e₁.1) = e.1
      abel
  eqW e₁ x x' h e₂ := by
    refine Prod.ext (funext fun i => ?_) rfl
    have h1 := congrFun (congrArg Prod.fst h) i
    change ((e₁.1 i + x i : ℤ) : ZMod (Lf : ℕ)) = ((e₁.1 i + liftPt x' i : ℤ) : ZMod (Lf : ℕ)) at h1
    change ((e₂.1 i + x i : ℤ) : ZMod (Lf : ℕ)) = ((e₂.1 i + liftPt x' i : ℤ) : ZMod (Lf : ℕ))
    push_cast at h1 ⊢
    rw [add_left_cancel h1]
  exQ i e₁ e := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨proj Lc y, ?_⟩
      rw [← hy]
      refine Prod.ext (funext fun j => ?_) rfl
      change ((e₁.1 j + K.b * ((y j : ZMod (Lc : ℕ)).val : ℤ) : ℤ) : ZMod (Lf : ℕ)) =
        ((e₁.1 j + K.b * y j : ℤ) : ZMod (Lf : ℕ))
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.val_intCast]
      have h1 := Int.emod_add_mul_ediv (y j) (Lc : ℕ)
      refine ⟨y j / (Lc : ℕ), ?_⟩
      have h2 : ((Lf : ℕ) : ℤ) = K.b * (Lc : ℕ) := by exact_mod_cast hL
      rw [h2]
      linear_combination (K.b : ℤ) * (-h1)
    · rintro ⟨y', hy'⟩
      have h2 : ((Lf : ℕ) : ℤ) = K.b * (Lc : ℕ) := by exact_mod_cast hL
      have h1 : ∀ j, ∃ k : ℤ, e.1 j - (e₁.1 j + K.b * liftPt y' j) = (Lf : ℕ) * k := fun j => by
        have h3 := congrFun (congrArg Prod.fst hy') j
        change ((e₁.1 j + K.b * liftPt y' j : ℤ) : ZMod (Lf : ℕ)) = ((e.1 j : ℤ) : ZMod (Lf : ℕ)) at h3
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
      choose k hk using h1
      have h5 : e₁.2 = e.2 := (congrArg Prod.snd hy' :)
      refine ⟨fun j => liftPt y' j + (Lc : ℕ) * k j, Prod.ext (funext fun j => ?_) h5⟩
      change e₁.1 j + K.b * (liftPt y' j + (Lc : ℕ) * k j) = e.1 j
      have h3 := hk j
      rw [h2] at h3
      linear_combination -h3
  eqQ i e₁ y y' h := by
    have hb : (K.b : ℤ) ≠ 0 := by exact_mod_cast (Lib.Misc.K_b_pos K).ne'
    have h2 : ((Lf : ℕ) : ℤ) = K.b * (Lc : ℕ) := by exact_mod_cast hL
    have h1 : ∀ j, ((Lf : ℕ) : ℤ) ∣ K.b * liftPt y' j - K.b * y j := fun j => by
      have h3 := congrFun (congrArg Prod.fst h) j
      change ((e₁.1 j + K.b * y j : ℤ) : ZMod (Lf : ℕ)) = ((e₁.1 j + K.b * liftPt y' j : ℤ) : ZMod (Lf : ℕ)) at h3
      have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
      rwa [add_sub_add_left_eq_sub] at h4
    constructor
    · refine Prod.ext (funext fun j => ?_) rfl
      have h3 := h1 j
      rw [h2, ← mul_sub] at h3
      have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (Int.dvd_of_mul_dvd_mul_left hb h3)
      change ((y j : ℤ) : ZMod (Lc : ℕ)) = y' j
      rw [h4]
      change (((y' j).val : ℤ) : ZMod (Lc : ℕ)) = y' j
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · intro e₂
      refine Prod.ext (funext fun j => ?_) rfl
      change ((e₂.1 j + K.b * y j : ℤ) : ZMod (Lf : ℕ)) = ((e₂.1 j + K.b * liftPt y' j : ℤ) : ZMod (Lf : ℕ))
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, add_sub_add_left_eq_sub]
      exact h1 j

end YMFlow.M2.Proofs.CritCoeff
