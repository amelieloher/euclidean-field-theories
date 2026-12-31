module

public import YMFlow.M3.Proofs.Generator.Dat
public import YMFlow.M3.Proofs.Generator.Lev14

/-!
# l.generator, helper: `Ĩ₀ - 𝓘₀` annihilates the constants, and gains one order on a family with coarse first labels
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Taylor YMFlow.Lib.Resolvent

/-! ## A family with coarse points as first labels is its own lead -/

section Lead

variable {N b : ℕ} {X : Lie N} {κ κ' κ₀ : JSpace} {a : ℤ}

/-- The frame coefficients of a covariant kernel commute with `ad_X`. -/
theorem fc_comm {S S' : Type} (dS : SiteData S) (dS' : SiteData S') {F : TKer N S S'} (h : F.CommColourX X) (j : Fin 3)
    (s : S) (s' : S') : Commute (fc X dS dS' F j s s') (adMat X) := by
  have hj : (j : ℕ) ≤ 2 := by omega
  have e1 := tcM_mul_const (smM_frame X dS dS' F s s') (adMat X) hj
  have e2 := tcM_const_mul (adMat X) (smM_frame X dS dS' F s s') hj
  exact e1.symm.trans ((congrArg (tcM_Scaling j) (funext fun t => (commute_frame h t s s').eq)).trans e2)

/-- **A family of a class with coarse points as first labels is given by lead functions.** -/
theorem lead_coarse {F : ℝ → TKer N JSpace.coarseP.Ty κ'.Ty} (h : Rep X b .coarseP κ' a F) :
    ∃ Fl : LFam N, Compositions.IsLeadFun X a Fl ∧ ∀ R : ℝ, 2 ≤ R → Compositions.leadL b X .coarseP κ' Fl R = F R := by
  classical
  obtain ⟨P, hP1, hP2, -⟩ := exists_pj (adMat X) (YMFlow.Lib.SUChart.adMat_transpose X)
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  refine ⟨fun _ R j τ α β x => if hR : 2 ≤ R then pj P (φ j ⟨R, hR⟩) (false, 0, none) τ α β x else 0,
    lead_of_sym (c := c) (fun j => ?_) fun o R j τ y hR => ?_, fun R hR => ?_⟩
  · have h3 := (pj_sym P (h1 j)).comp fun p : Rg × Option Dir × TyJ × LieIdx N × LieIdx N =>
      (p.1, ((false, 0, none) : TyJ), p.2.2.1, p.2.2.2.1, p.2.2.2.2)
    convert h3 using 1
    funext p x
    show (if hR : 2 ≤ p.1.1 then _ else _) = _
    rw [dif_pos p.1.2]
  · simp only [dif_pos hR]
    exact (hP1 _).symm
  · rw [leadL_eq]
    refine Eq.trans ?_ (ofFrame_frPoly X (JSpace.coarseP.sites b) (κ'.sites b) (F R))
    refine congrArg (leadK X b .coarseP κ') ?_
    funext j s s' α β
    show (1 : ℝ) * (if hR : 2 ≤ R then pj P (φ j ⟨R, hR⟩) (false, 0, none) (κ'.typ b s') α β _ else 0) = _
    rw [dif_pos hR, one_mul]
    have e1 : (fun γ δ => φ j ⟨R, hR⟩ (false, 0, none) (κ'.typ b s') γ δ ((JSpace.coarseP.sites b).pos s - (κ'.sites b).pos s')) =
        fc X (JSpace.coarseP.sites b) (κ'.sites b) (F R) j s s' := by
      funext γ δ; exact (h2 j ⟨R, hR⟩ s s' γ δ).symm
    show P _ α β = _
    rw [e1, hP2 _ (fc_comm _ _ (h.comm R hR).2 j s s')]

variable (hC : Compositions.Stmt N)
include hC

/-- **One order is gained** if the local kernel annihilates the constants. -/
theorem gain_one (hb : 1 ≤ b) (hX : ‖X‖ = 1) {E : TKer N κ.Ty JSpace.coarseP.Ty} (hE : Jk X b κ .coarseP E)
    (h0 : ∀ c, E.MapsAtZero (Compositions.jAffine b .coarseP c 0) 0) {F : ℝ → TKer N JSpace.coarseP.Ty κ'.Ty}
    (h : Rep X b .coarseP κ' a F) : Rep X b κ κ' (a - 1) fun R => E.mul (F R) := by
  obtain ⟨Fl, h1, h2⟩ := lead_coarse h
  have h3 : Rep X b .coarseP κ' (a - 2) fun R => F R - Compositions.leadL b X .coarseP κ' Fl R :=
    Rep.zero.congr fun R hR => by rw [h2 R hR, sub_self]
  exact Rep.ofClass hb (((hC b hb X hX κ .coarseP κ' a E hE.exp hE.mag hE.col).2.2.1 F Fl h1 h.toClass h3.toClass).2.1 h0)

end Lead

theorem jk_sub {N b : ℕ} {X : Lie N} {κ κ' : JSpace} {F G : TKer N κ.Ty κ'.Ty} (h : Jk X b κ κ' F) (h' : Jk X b κ κ' G) :
    Jk X b κ κ' (F - G) := by
  obtain ⟨C, c, hc, h1⟩ := h.exp
  obtain ⟨C', c', hc', h1'⟩ := h'.exp
  refine ⟨⟨|C| + |C'|, min c c', lt_min hc hc', fun j s s' α β => ?_⟩, YMFlow.Lib.Torus.commMagnetic_sub h.mag h'.mag,
    YMFlow.Lib.Misc.commColourX_sub h.col h'.col⟩
  have e0 := YMFlow.Lib.Misc.enorm4_nonneg ((κ.sites b).pos s - (κ'.sites b).pos s')
  refine (le_of_eq (congrArg abs (taylorCoeff_frame_sub X _ _ F G j s s' α β))).trans ((abs_sub _ _).trans ?_)
  rw [add_mul]
  have hm : min c c' ≤ c := min_le_left _ _
  have hm' : min c c' ≤ c' := min_le_right _ _
  refine add_le_add ((h1 j s s' α β).trans (mul_le_mul (le_abs_self C) ?_ (Real.exp_pos _).le (abs_nonneg C)))
    ((h1' j s s' α β).trans (mul_le_mul (le_abs_self C') ?_ (Real.exp_pos _).le (abs_nonneg C')))
  all_goals exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by assumption) e0))

/-! ## `𝓘₀` -/

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {J : JointData N} {X : Lie N}

/-- The support of `𝓘₀`. -/
theorem base_iff (hb : 1 ≤ K.b) (x y : Pt ℤ) : cellBaseZ K.b x = coarseZ K.b y ↔ ∀ i, x i / (K.b : ℤ) = y i := by
  have h1 : (K.b : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hb)
  constructor
  · intro h i; exact mul_left_cancel₀ h1 (congrFun h i)
  · intro h; funext i; show (K.b : ℤ) * _ = (K.b : ℤ) * _; rw [h i]

theorem Iz_frame : IzeroKer K X = TKer.ofFrame X (finePtSites K.b) ptSites fun _ x y =>
    if cellBaseZ K.b x = coarseZ K.b y then 1 else 0 := by
  funext n x y α β
  unfold IzeroKer TKer.ofFrame
  by_cases h : cellBaseZ K.b x = coarseZ K.b y
  · rw [if_pos h]; simp only [if_pos h, mul_one]; rfl
  · rw [if_neg h]; simp only [if_neg h, mul_zero]; exact (taylorCoeff_zero_fun _).symm

/-- `𝓘₀` is a local covariant kernel. -/
theorem jk_Iz (hb : 1 ≤ K.b) : Jk X K.b .fineP .coarseP (IzeroKer K X) := by
  have hs : ∀ x y : Pt ℤ, SmM fun _ : ℝ => if cellBaseZ K.b x = coarseZ K.b y then (1 : LieEnd N) else 0 :=
    fun x y α β => contDiff_const
  have hc : ∀ (_ : ℝ) (x y : Pt ℤ), Commute (if cellBaseZ K.b x = coarseZ K.b y then (1 : LieEnd N) else 0) (adMat X) :=
    fun _ x y => by split_ifs; exacts [Commute.one_left _, Commute.zero_left _]
  have hi : ∀ (_ : ℝ) (u x y : Pt ℤ), (if cellBaseZ K.b (x + coarseZ K.b u) = coarseZ K.b (y + u) then (1 : LieEnd N) else 0) =
      if cellBaseZ K.b x = coarseZ K.b y then 1 else 0 := fun _ u x y => by
    have h1 : (K.b : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hb)
    refine if_congr ?_ rfl rfl
    rw [base_iff hb, base_iff hb]
    refine forall_congr' fun i => ?_
    show (x i + (K.b : ℤ) * u i) / (K.b : ℤ) = y i + u i ↔ _
    rw [Int.add_mul_ediv_left _ _ h1, add_left_inj]
  obtain ⟨B, hB⟩ := ((off_fin hb).image fun o : Pt ℤ => enorm4 ((K.b : ℝ)⁻¹ • ptR o)).bddAbove
  refine jk_range hb (r := B) ?_ ?_ fun n x y h => ?_
  · rw [Iz_frame]
    exact YMFlow.Lib.Torus.commMagnetic_ofFrame (shiftPos hb .fineP) (shiftPos hb .coarseP) hs hc hi
  · rw [Iz_frame]
    exact YMFlow.Lib.Torus.commColourX_ofFrame _ _ hs hc
  · funext α β
    refine if_neg fun h1 => ?_
    have e1 : (finePtSites K.b).pos x - ptR y = (K.b : ℝ)⁻¹ • ptR (cellOffZ K.b x) := by
      have h2 := (base_iff hb x y).1 h1
      have h3 : (K.b : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hb)
      funext i
      show (K.b : ℝ)⁻¹ * (x i : ℝ) - (y i : ℝ) = (K.b : ℝ)⁻¹ * ((x i % (K.b : ℤ) : ℤ) : ℝ)
      have h4 : (x i : ℝ) = K.b * (y i : ℝ) + ((x i % (K.b : ℤ) : ℤ) : ℝ) := by
        have := Int.mul_ediv_add_emod (x i) (K.b : ℤ)
        rw [h2 i] at this
        exact_mod_cast this.symm
      rw [h4, mul_add, inv_mul_cancel_left₀ h3]; ring
    have h5 := hB ⟨cellOffZ K.b x, ⟨x, rfl⟩, rfl⟩
    have h6 : B < enorm4 ((finePtSites K.b).pos x - ptR y) := h
    rw [e1] at h6
    exact absurd h6 (not_lt.2 h5)

theorem Iz_at (x y : Pt ℤ) : IzeroKer K X 0 x y = if cellBaseZ K.b x = coarseZ K.b y then 1 else 0 := by
  funext α β
  unfold IzeroKer
  split_ifs
  · refine (taylorCoeff_zero_eq _).trans ?_
    rw [YMFlow.Lib.SUChart.Upsilon_eq_Ex, mul_zero, YMFlow.Lib.SUChart.Ex_zero]
  · rfl

/-- `𝓘₀` maps constants to constants. -/
theorem Iz_const (hb : 1 ≤ K.b) (c : Lie N) : (IzeroKer K X).MapsAtZero (fun _ => c) fun _ => c := fun x => by
  set y₀ : Pt ℤ := fun i => x i / (K.b : ℤ)
  have h1 : ∀ y, y ≠ y₀ → matAct (IzeroKer K X 0 x y) c = 0 := fun y hy => by
    rw [Iz_at, if_neg fun h => hy (funext fun i => ((base_iff hb x y).1 h i).symm), ← zero_smul ℝ (1 : LieEnd N),
      YMFlow.Lib.SUChart.matAct_smul_left, zero_smul]
  have h2 : matAct (IzeroKer K X 0 x y₀) c = c := by
    rw [Iz_at, if_pos ((base_iff hb x y₀).2 fun _ => rfl), YMFlow.Lib.SUChart.matAct_one]
  refine ⟨summable_of_ne_finset_zero (s := {y₀}) fun y hy => ?_, (tsum_eq_single y₀ h1).trans h2⟩
  rw [h1 y (by simpa using hy), norm_zero]

theorem maps_sub {S S' : Type} {F G : TKer N S S'} {f : S' → Lie N} {g g' : S → Lie N} (h : F.MapsAtZero f g)
    (h' : G.MapsAtZero f g') : (F - G).MapsAtZero f (g - g') := fun s => by
  have e : ∀ s', matAct ((F - G) 0 s s') (f s') = matAct (F 0 s s') (f s') - matAct (G 0 s s') (f s') := fun s' => by
    show matAct (F 0 s s' - G 0 s s') _ = _
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (G 0 s s'), YMFlow.Lib.SUChart.matAct_add_left, YMFlow.Lib.SUChart.matAct_smul_left,
      neg_one_smul, ← sub_eq_add_neg]
  obtain ⟨s1, e1⟩ := h s
  obtain ⟨s2, e2⟩ := h' s
  constructor
  · simp only [e]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _) (s1.add s2)
  · show ∑' s', _ = g s - g' s
    simp only [e]
    rw [s1.of_norm.tsum_sub s2.of_norm, ← e1, ← e2]; rfl

end YMFlow.M3.Proofs.Generator
