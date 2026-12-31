module

public import YMFlow.M3.Proofs.Joint.RotQ
public import YMFlow.M3.Proofs.Joint.Trans
public import YMFlow.M3.Proofs.Joint.CopInv
public import YMFlow.M3.Proofs.Joint.Gop
public import YMFlow.M3.Proofs.Joint.TreeL

/-!
# x.joint, helper: the operators of l.fixedfield on the links

`𝒦̃ + q̃*q̃ = TMT*` (`Pt_eq`), and the consequences of l.fixedfield (ii), `1 - q̃𝒥 = 𝒦`, and of `𝒞⁻¹𝒞 = 1` for the kernel
`Z̃ = I𝒞I*q̃*` on the links (`exists_Zt`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Misc YMFlow.Lib.SUChart YMFlow.Lib.Graphs

variable {N : ℕ}

/-! ## The rotations are local -/

theorem loc_rot {S : Type} (dS : SiteData S) (X : Lie N) {a : S → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ s, |a s| ≤ C * (1 + enorm4 (dS.pos s))) : YMFlow.Lib.Resolvent.Loc dS dS (rot X a) := by
  set B : ℝ := ∑ n : Fin 3, ∑ α, ∑ β, |(adMat X ^ (n : ℕ)) α β|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBn : ∀ (n : Fin 3) α β, |(adMat X ^ (n : ℕ)) α β| ≤ B := fun n α β => by
    refine le_trans ?_ (Finset.single_le_sum (f := fun n : Fin 3 => ∑ α, ∑ β, |(adMat X ^ (n : ℕ)) α β|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ n))
    refine le_trans ?_ (Finset.single_le_sum (f := fun α => ∑ β, |(adMat X ^ (n : ℕ)) α β|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ α))
    exact Finset.single_le_sum (f := fun β => |(adMat X ^ (n : ℕ)) α β|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)
  refine ll_of_bound (D := fun p q => |wS dS p - wS dS q|) (C := 3 * ((C + 1) ^ 2 * B)) (c := 1) (κ := 1) (p := 2)
    (wS_one_le _) (wS_one_le _) (fun _ _ => abs_nonneg _) (by positivity) one_pos zero_le_one (fun p q => ?_)
    (fun p q => ?_) fun p q => ?_
  · have hw := wS_one_le dS p
    by_cases h : p.1 = q.1
    · have hD : |wS dS p - wS dS q| = 0 := by unfold wS; rw [h, sub_self, abs_zero]
      simp only [hD, mul_zero, neg_zero, Real.exp_zero, mul_one]
      rw [mul_assoc]
      refine n3_le_of _ _ fun n => ?_
      rw [YMFlow.Lib.Resolvent.tl_lab_apply, rot, if_pos h, YMFlow.Lib.Taylor.tcM_Ex, Matrix.smul_apply, smul_eq_mul, abs_mul]
      have h1 : |a p.1 ^ (n : ℕ) / ((n : ℕ).factorial : ℝ)| ≤ ((C + 1) * wS dS p) ^ 2 := by
        rw [abs_div, abs_pow, Nat.abs_cast]
        have h2 : |a p.1| ≤ (C + 1) * wS dS p := (ha p.1).trans (by
          show C * wS dS p ≤ _
          nlinarith)
        have h3 : 1 ≤ (C + 1) * wS dS p := by nlinarith
        have h4 : (1 : ℝ) ≤ ((n : ℕ).factorial : ℝ) := by exact_mod_cast (n : ℕ).factorial_pos
        refine (div_le_self (by positivity) h4).trans ((pow_le_pow_left₀ (abs_nonneg _) h2 _).trans ?_)
        exact pow_le_pow_right₀ h3 (by omega)
      refine (mul_le_mul h1 (hBn n _ _) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    · have h0 : n3 (tl (rot X a).lab p q) = 0 := by
        unfold n3
        simp only [YMFlow.Lib.Resolvent.tl_lab_apply, rot, if_neg h, Matrix.zero_apply, abs_zero, add_zero]
      rw [h0]
      positivity
  · have h1 := wS_one_le dS q
    have h2 := le_abs_self (wS dS p - wS dS q)
    nlinarith [abs_nonneg (wS dS p - wS dS q)]
  · have h1 := wS_one_le dS p
    have h2 := neg_abs_le (wS dS p - wS dS q)
    nlinarith [abs_nonneg (wS dS p - wS dS q)]

theorem abs_theta_le (e : Link ℤ) : |YMFlow.Lib.Taylor.theta e| ≤ 1 * (1 + enorm4 (midpt e)) ∧
    |((e.1 0 : ℤ) : ℝ)| ≤ 1 + enorm4 (midpt e) := by
  have h1 := abs_le_enorm4 (midpt e) 0
  have h2 : |midpt e 0 - ((e.1 0 : ℤ) : ℝ)| ≤ 1 / 2 := by
    have : midpt e 0 - ((e.1 0 : ℤ) : ℝ) = (1 / 2 : ℝ) * Pi.single (M := fun _ : Dir => ℝ) e.2 1 0 := by
      simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [this, Pi.single_apply]
    split_ifs <;> norm_num
  have h3 : |((e.1 0 : ℤ) : ℝ)| ≤ 1 + enorm4 (midpt e) := by
    have := abs_sub_abs_le_abs_sub ((e.1 0 : ℤ) : ℝ) (midpt e 0)
    rw [abs_sub_comm] at this
    linarith
  refine ⟨?_, h3⟩
  have h4 : |YMFlow.Lib.Laplace.th1 e| ≤ |((e.1 0 : ℤ) : ℝ)| := by
    unfold YMFlow.Lib.Laplace.th1
    split_ifs <;> simp
  unfold YMFlow.Lib.Taylor.theta
  rw [abs_div, abs_two]
  linarith [abs_nonneg ((e.1 0 : ℤ) : ℝ)]

theorem loc_theta (X : Lie N) : YMFlow.Lib.Resolvent.Loc linkSites linkSites (rot X YMFlow.Lib.Taylor.theta) :=
  loc_rot linkSites X zero_le_one fun e => (abs_theta_le e).1

theorem abs_rF_le {b : ℕ} (hb : 0 < b) (e : Link ℤ) : |rF b e| ≤ 2 * b * (1 + enorm4 ((b : ℝ)⁻¹ • midpt e)) := by
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  obtain ⟨h1, h2⟩ := abs_theta_le e
  have h3 := YMFlow.Lib.Resolvent.one_add_enorm4_le hb (midpt e)
  set w := enorm4 ((b : ℝ)⁻¹ • midpt e)
  have hw : 0 ≤ w := enorm4_nonneg _
  have r2 : (0 : ℝ) ≤ ((e.1 1 % (b : ℤ) : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg (e.1 1) hb'.ne'
  have r3 : ((e.1 1 % (b : ℤ) : ℤ) : ℝ) ≤ b := by exact_mod_cast (Int.emod_lt_of_pos (e.1 1) hb').le
  have h4 : |YMFlow.Lib.Taylor.phB b e.1| ≤ (b * (1 + w)) * b := by
    unfold YMFlow.Lib.Taylor.phB
    rw [abs_mul, abs_of_nonneg r2]
    exact mul_le_mul (h2.trans h3) r3 r2 (by positivity)
  have h5 : |YMFlow.Lib.Taylor.theta e| ≤ (b * (1 + w)) * b := by
    rw [one_mul] at h1
    refine (h1.trans h3).trans (le_mul_of_one_le_right (by positivity) hbr)
  unfold rF
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ 2), div_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ?_
  have h6 : (b * (1 + w)) * b ≤ b * (1 + w) * b ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  linarith

theorem loc_rF {b : ℕ} (hb : 0 < b) (X : Lie N) : YMFlow.Lib.Resolvent.Loc (fineLinkSites b) (fineLinkSites b) (rot X (rF b)) :=
  loc_rot (fineLinkSites b) X (by positivity) fun e => abs_rF_le hb e

theorem loc_rot_neg {S : Type} {dS : SiteData S} {X : Lie N} {a : S → ℝ} (h : YMFlow.Lib.Resolvent.Loc dS dS (rot X a)) :
    YMFlow.Lib.Resolvent.Loc dS dS (rot X (-a)) := by
  rw [← rot_adj]
  exact h.adj

theorem lassoc {S S' S'' S''' : Type} {dS : SiteData S} {dS' : SiteData S'} {dS'' : SiteData S''}
    {dS''' : SiteData S'''} (hw : IsWt (wS (N := N) dS)) (hv : IsWt (wS (N := N) dS')) (hz : IsWt (wS (N := N) dS''))
    (hy : IsWt (wS (N := N) dS''')) {F : TKer N S S'} {G : TKer N S' S''} {H : TKer N S'' S'''} (hF : YMFlow.Lib.Resolvent.Loc dS dS' F)
    (hG : YMFlow.Lib.Resolvent.Loc dS' dS'' G) (hH : YMFlow.Lib.Resolvent.Loc dS'' dS''' H) : (F.mul G).mul H = F.mul (G.mul H) :=
  YMFlow.Lib.Resolvent.assoc_dlg' hv hz (hF.rd hw) hG (hH.cd hy).cg

end YMFlow.M3.Proofs.Joint
