module

public import YMFlow.M3.Proofs.Compare.Theta
public import YMFlow.Lib.Ward.RV10
public import YMFlow.Lib.Misc.RL2

/-!
# l.compare: the second half of `CalVAbsConv`

`Σ_p |𝔭_c 𝒢∘(c,p) 𝔭_p|` per coarse cell converges (B:553, "because `𝒢∘` decays exponentially"): the tadpole of the joint space grows
at most polynomially (`YMFlow.Lib.Ward.tadpole_joint_growth`) and `𝒢∘` decays exponentially in transport frames, hence in the original
frames with a factor polynomial in the position of the cell label (`YMFlow.Lib.Ward.n3_kernel_le`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

theorem pos_inl (b : ℕ) (e : Link ℤ) : (jointLinkSites b).pos (Sum.inl e) = (fineLinkSites b).pos e := rfl

private theorem exp_pow_le {c A ex ey dxy dyx : ℝ} {k : ℕ} (hA : ∀ r : ℝ, 0 ≤ r → (1 + r) ^ k ≤ A * Real.exp (c / 2 * r))
    (hx : 0 ≤ (1 + ex) ^ k) (hex : 0 ≤ ex) (hey : 0 ≤ ey) (hd0 : 0 ≤ dxy) (hd : dyx = dxy) (htri : ey ≤ ex + dyx) :
    Real.exp (-(c * dxy)) * (1 + ey) ^ k ≤ (1 + ex) ^ k * A * Real.exp (-(c / 2 * dyx)) := by
  subst hd
  have h1 : 1 + ey ≤ (1 + ex) * (1 + dyx) := by nlinarith
  have h2 : (1 + ey) ^ k ≤ (1 + ex) ^ k * (A * Real.exp (c / 2 * dyx)) := by
    refine (pow_le_pow_left₀ (by linarith) h1 k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hA _ hd0) hx
  calc Real.exp (-(c * dyx)) * (1 + ey) ^ k ≤ Real.exp (-(c * dyx)) * ((1 + ex) ^ k * (A * Real.exp (c / 2 * dyx))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = (1 + ex) ^ k * A * (Real.exp (c / 2 * dyx) * Real.exp (-(c * dyx))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- An exponential times a polynomial in the position is summable over the fine links. -/
theorem sm_link_exp {b : ℕ} (hb : 0 < b) {c : ℝ} (hc : 0 < c) (k : ℕ) (x : Dir → ℝ) :
    Summable fun e : Link ℤ => Real.exp (-(c * enorm4 (x - (fineLinkSites b).pos e))) * (1 + enorm4 ((fineLinkSites b).pos e)) ^ k := by
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc) k
  have hs : Summable fun e : Link ℤ => Real.exp (-(c / 2 * enorm4 ((fineLinkSites b).pos e - x))) :=
    ((summable_sites (sok_jointLink hb) (finCell_jointLink hb) (half_pos hc) x).comp_injective Sum.inl_injective).congr fun e => by
      rw [Function.comp_apply, pos_inl]
  have e4 := YMFlow.Lib.Misc.enorm4_nonneg
  have hx : 0 ≤ (1 + enorm4 x) ^ k := pow_nonneg (by linarith [e4 x]) k
  refine Summable.of_nonneg_of_le (fun e => mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [e4 ((fineLinkSites b).pos e)]) k))
    (fun e => ?_) (hs.mul_left ((1 + enorm4 x) ^ k * A))
  have ht := YMFlow.Lib.Taylor.enorm4_add_le x ((fineLinkSites b).pos e - x)
  rw [add_sub_cancel] at ht
  exact exp_pow_le hA hx (e4 x) (e4 _) (e4 _) (YMFlow.Lib.Misc.enorm4_sub_comm _ _) ht

/-- **The pairing of a polynomially growing vector with `𝒢∘` per coarse cell converges absolutely.** -/
theorem sm_tadGo {b : ℕ} (hb : 0 < b) {X : Lie N} {f : JLab N → T3} {Go : TKer N (Link ℤ) (Link ℤ)}
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ i, n3 (f i) ≤ C * (1 + enorm4 ((jointLinkSites b).pos i.1)) ^ k)
    (hG : Go.ExpDecay X (fineLinkSites b) (fineLinkSites b)) (n : Fin 3) :
    Summable fun p : (((Dir → Fin b) × Dir) × LieIdx N) × FLab N =>
      |coefProd ![fun m => f (Sum.inl (fineCellLab b p.1).1, (fineCellLab b p.1).2) m,
        fun m => Go m (fineCellLab b p.1).1 p.2.1 (fineCellLab b p.1).2 p.2.2, fun m => f (Sum.inl p.2.1, p.2.2) m] n| := by
  obtain ⟨C, hC, k, hf⟩ := hf
  obtain ⟨c, hc, B, hB, hK⟩ := n3_kernel_le (X := X) (dS := fineLinkSites b) (dS' := fineLinkSites b) (F := fun _ : Unit => Go)
    (by obtain ⟨C, c, hc, h⟩ := hG; exact ⟨C, c, hc, fun _ => h⟩)
  let P := (fineLinkSites b).pos
  let g : (((Dir → Fin b) × Dir) × LieIdx N) × FLab N → ℝ := fun p =>
    n3 (f (Sum.inl (fineCellLab b p.1).1, (fineCellLab b p.1).2)) * (B * (1 + enorm4 (P (fineCellLab b p.1).1)) ^ 2) * C *
      (Real.exp (-(c * enorm4 (P (fineCellLab b p.1).1 - P p.2.1))) * (1 + enorm4 (P p.2.1)) ^ k)
  have hg0 : ∀ p, 0 ≤ g p := fun p => by
    have := n3_nonneg (f (Sum.inl (fineCellLab b p.1).1, (fineCellLab b p.1).2))
    have := YMFlow.Lib.Misc.enorm4_nonneg (P p.2.1)
    positivity
  have hg : Summable g := by
    refine (summable_prod_of_nonneg hg0).2 ⟨fun a => ?_, Summable.of_finite⟩
    have h1 := (sm_link_exp hb hc k (P (fineCellLab b a).1)).mul_left
      (n3 (f (Sum.inl (fineCellLab b a).1, (fineCellLab b a).2)) * (B * (1 + enorm4 (P (fineCellLab b a).1)) ^ 2) * C)
    refine (summable_prod_of_nonneg fun y => hg0 (a, y)).2 ⟨fun _ => Summable.of_finite, ?_⟩
    refine (h1.mul_left (Fintype.card (LieIdx N) : ℝ)).congr fun e => ?_
    simp only [g, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hS : Sm fun p : (((Dir → Fin b) × Dir) × LieIdx N) × FLab N =>
      f (Sum.inl (fineCellLab b p.1).1, (fineCellLab b p.1).2) * tl Go.lab (fineCellLab b p.1) p.2 * f (Sum.inl p.2.1, p.2.2) := by
    refine Sm.of_le hg fun p => ?_
    have h1 : n3 (tl Go.lab (fineCellLab b p.1) p.2) ≤ B * (1 + enorm4 (P (fineCellLab b p.1).1)) ^ 2 *
        Real.exp (-(c * enorm4 (P (fineCellLab b p.1).1 - P p.2.1))) :=
      hK () (fineCellLab b p.1).1 p.2.1 (fineCellLab b p.1).2 p.2.2 _ (.inl rfl)
    have h2 : n3 (f (Sum.inl p.2.1, p.2.2)) ≤ C * (1 + enorm4 (P p.2.1)) ^ k := hf (Sum.inl p.2.1, p.2.2)
    have h0 := n3_nonneg (f (Sum.inl (fineCellLab b p.1).1, (fineCellLab b p.1).2))
    have h3 := YMFlow.Lib.Misc.enorm4_nonneg (P p.2.1)
    have h4 : 0 ≤ C * (1 + enorm4 (P p.2.1)) ^ k := by positivity
    refine (n3_mul_le _ _).trans ((mul_le_mul (n3_mul_le _ _) h2 (n3_nonneg _) (mul_nonneg h0 (n3_nonneg _))).trans ?_)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h0) h4).trans (le_of_eq ?_)
    simp only [g]
    ring
  exact (hS.abs n).congr fun p => by rw [T3.coefProd_three]; rfl

variable {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {X : Lie N} {J : JointData N}

/-- **`CalVAbsConv` for every `ϑ`** (the first conjunct of l.compare). -/
theorem theta_calVAbsConv (hW : Ward.Stmt N ε K) (hJ : Joint.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1)
    (hV : J.Valid K (Fd.Winf 0) X) (H : HaarChart N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) (ϑ : ℝ) :
    J.CalVAbsConv K (Fd.Winf 0) X (Fd.Winf 1) H χ R ϑ := by
  refine ⟨theta_absConv hW hJ hq hX hV H hχ hR ϑ, fun n => ?_⟩
  obtain ⟨-, hGm, hGc, -, hGp, hNm, hNc, -, hNp, -⟩ := theta_isPair hJ hq hX hV hR ϑ
  obtain ⟨C, hC, k, h⟩ := tadpole_joint_growth K X (Fd.Winf 0) (Fd.Winf 1) H hGm hGc hGp hNm hNc hNp
  refine sm_tadGo (YMFlow.Lib.Misc.K_b_pos K)
    (f := fun i => T3.mk fun m => (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).tadpole (J.pairTheta K X R ϑ).1.lab
      (J.pairTheta K X R ϑ).2.lab i m) ⟨3 * C, by positivity, k, fun i => ?_⟩ hV.2.2.1.2.1 n
  have h0 := h i 0
  have h1 := h i 1
  have h2 := h i 2
  simp only [n3, T3.mk_apply]
  linarith

end YMFlow.M3.Proofs.Compare
