module

public import YMFlow.M3.Proofs.Kernels.GFam
public import YMFlow.M3.Proofs.Kernels.AssS

/-!
# l.kernels, helper: `gU` satisfies `GData`

The polynomial growth of `Gs` from the classes at infinity, and the collection of the properties of `gU`.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ} {X : Lie N} {p : ℕ → Us → Us → LieEnd N} {F h : EntF N}

lemma cl_growth {f : (Dir → ℝ) → ℂ} (hf : IsCl 2 1 f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 1 / 4 ≤ ‖x‖ → ‖f x‖ ≤ C * (1 + ‖x‖) ^ 3 := by
  obtain ⟨C, hC, hb⟩ := (hf.2 0).nonneg
  refine ⟨C, hC, fun x hx => ?_⟩
  have h1 := hb x hx
  rw [norm_iteratedFDerivWithin_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have h2 : Lg x ≤ 1 + ‖x‖ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + ‖x‖ by positivity)
    unfold Lg; linarith
  have h3 : ‖x‖ ^ ((2 : ℝ) - ((0 : ℕ) : ℝ)) = ‖x‖ ^ 2 := by
    rw [Nat.cast_zero, sub_zero]; exact Real.rpow_natCast ‖x‖ 2
  unfold wt
  rw [h3, pow_one, pow_succ (1 + ‖x‖) 2]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2) h2 (Lg_pos x).le (by positivity)

lemma gs_growth (C : Corr χ X p F h) (R : ℝ) {n : ℕ} (hn : n ≤ 2) (o o' : Option Dir) (α β : LieIdx N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d ∈ cosU o o', ‖Gs χ X p h R n o o' α β d‖ ≤ A * (1 + ‖d‖) ^ 3 := by
  have hc : IsCl 2 1 (VV X F R n o o' α β) := (C.isCl_VV R hn o o' α β).mono (by
    have : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    linarith) le_rfl
  obtain ⟨A, hA, hb⟩ := cl_growth hc
  refine ⟨A + ‖Gs χ X p h R n o o' α β 0‖, by positivity, fun d hd => ?_⟩
  have h1 : 1 ≤ (1 + ‖d‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg d])
  rw [add_mul]
  rcases cosU_dich hd with rfl | h2
  · have : 0 ≤ A * (1 + ‖(0 : Dir → ℝ)‖) ^ 3 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (Gs χ X p h R n o o' α β 0))
    linarith
  · rw [C.Gs_eq R hn o o' α β hd]
    have : 0 ≤ ‖Gs χ X p h R n o o' α β 0‖ * (1 + ‖d‖) ^ 3 := by positivity
    linarith [hb d (by linarith)]

lemma gro_gU (C : Corr χ X p F h) (R : ℝ) : Gro (gU χ X p h R) := fun n hn => by
  choose A hA hb using fun (o o' : Option Dir) (α β : LieIdx N) => gs_growth C R hn o o' α β
  refine ⟨∑ o, ∑ o', ∑ α, ∑ β, A o o' α β, 3, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hA _ _ _ _, fun u u' => ?_⟩
  have h1 : ∑ α, ∑ β, A u.2 u'.2 α β ≤ ∑ o, ∑ o', ∑ α, ∑ β, A o o' α β := by
    have h0 : ∀ o o', 0 ≤ ∑ α, ∑ β, A o o' α β := fun o o' =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hA _ _ _ _
    exact (Finset.single_le_sum (f := fun o' => ∑ α, ∑ β, A u.2 o' α β) (fun o' _ => h0 _ o') (Finset.mem_univ u'.2)).trans
      (Finset.single_le_sum (f := fun o => ∑ o', ∑ α, ∑ β, A o o' α β)
        (fun o _ => Finset.sum_nonneg fun o' _ => h0 o o') (Finset.mem_univ u.2))
  have h2 : (1 + ‖padL.pos u - padL.pos u'‖) ^ 3 ≤ ((1 + ‖padS.pos u‖) * (1 + ‖padS.pos u'‖)) ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    show 1 + ‖padL.pos u - padL.pos u'‖ ≤ (1 + ‖padL.pos u‖) * (1 + ‖padL.pos u'‖)
    nlinarith [norm_sub_le (padL.pos u) (padL.pos u'), norm_nonneg (padL.pos u), norm_nonneg (padL.pos u')]
  calc ‖gU χ X p h R n u u'‖ ≤ ∑ α, ∑ β, |gU χ X p h R n u u' α β| := Lib.Resolvent.norm_le_entries _
    _ ≤ ∑ α, ∑ β, A u.2 u'.2 α β * (1 + ‖padL.pos u - padL.pos u'‖) ^ 3 := by
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
        rw [gU_apply hn]
        exact (abs_re_le_norm _).trans (hb u.2 u'.2 α β _ (pos_mem u u'))
    _ = (∑ α, ∑ β, A u.2 u'.2 α β) * (1 + ‖padL.pos u - padL.pos u'‖) ^ 3 := by simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) ((Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        hA _ _ _ _).trans h1)

/-- **The properties of `gU`.** -/
theorem gData_gU {ε : ℝ} {K : Construction N ε} {q : ℕ} (hK : M2.KmAll.Stmt N ε K) (hI : M2.Image.Stmt N ε K)
    (Fd : M2.PertFlow K q) (hX : ‖X‖ ≤ 1) (hχ : IsCutoff χ)
    (C : Corr χ X (pU (Fd.Winf 0).toLocalTerms X) F h) (R : ℝ) :
    GData (Fd.Winf 0).toLocalTerms X (gU χ X (pU (Fd.Winf 0).toLocalTerms X) h R) := by
  have S := symP_pU hK hI Fd hX
  have hAv : ∀ n, ComO (AmU X) (symF (vU N) n) := fun n => by rw [AmU_eq]; exact comO_vU (adMat X) n
  refine
    { tr := gU_tr hχ C S
      com := fun n u u' => (gU_cm hχ C S (Commute.refl _) (fun n => comO_pU _ hX (cmP_adMat _ hX) n) n u u').symm
      sh := gU_shift
      iv := gU_inv hχ C S
      gro := gro_gU C R
      pg := fun m hm u u'' => conv_pg hχ C S hm u u''
      gv := fun m hm u u'' => conv_gv hχ C S vData_vU hAv (stp_pv hI (Fd.Winf 0) hX) hm u u''
      cent := fun k hk n u u' => gU_cm hχ C S (centr_comm (W := (Fd.Winf 0).toLocalTerms) hX hk)
        (fun n => comO_pU _ hX (cmP_adSUMat _ hX hk) n) n u u'
      perm := fun π => gU_perm hχ C S π (pU0_sym (Fd.Winf 0) hX _ (permLS π) (pull_perm π))
      refl := fun k => gU_refl hχ C S k (pU0_sym (Fd.Winf 0) hX _ (reflLS k) (pull_refl k))
      col := gU_colour hχ C S (pU0_scalar Fd hX) }

end YMFlow.M3.Proofs.Kernels
