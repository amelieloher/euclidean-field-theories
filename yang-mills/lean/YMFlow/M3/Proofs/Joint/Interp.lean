module

public import YMFlow.Lib.SUChart.SUChart12
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Critical.Critical10

/-!
# x.joint, helper: an interpolation `𝓘` (B:426-428)

Clause (5) of `Joint.Stmt`. In transport frames, `b⁻¹` times the multilinear interpolation, in each direction `i`,
from the coarse midpoints of the links of direction `i` to the fine midpoints of direction `i` (B:426, "Linear
interpolation in each coordinate from the coarse midpoints of each direction, in transport frames and divided by
`b`, is an example"): `𝓘(e,f) = [e.2 = f.2] b⁻¹ Π_k ĥ(x_k - y_k) Υ(x,y)`, `x = b⁻¹m_e`, `y = m_f`, `ĥ(s) = (1-|s|)₊`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow.Lib

variable {N : ℕ}

/-! ## The hat function -/

/-- The hat function `(1 - |s|)₊`. -/
def hat (s : ℝ) : ℝ := max 0 (1 - |s|)

theorem hat_neg (s : ℝ) : hat (-s) = hat s := by simp only [hat, abs_neg]

theorem hat_eq_zero {s : ℝ} (h : 1 ≤ |s|) : hat s = 0 := max_eq_left (by linarith)

/-- The two integers next to `s`. -/
def nbr (s : ℝ) : Finset ℤ := {⌊s⌋, ⌊s⌋ + 1}

theorem hat_sub_eq_zero {s : ℝ} {n : ℤ} (hn : n ∉ nbr s) : hat (s - n) = 0 := by
  simp only [nbr, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  apply hat_eq_zero
  rcases lt_or_gt_of_ne hn.1 with h | h
  · have : n ≤ ⌊s⌋ - 1 := by omega
    have : (n : ℝ) ≤ ⌊s⌋ - 1 := by exact_mod_cast this
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : ⌊s⌋ + 2 ≤ n := by omega
    have : (⌊s⌋ : ℝ) + 2 ≤ n := by exact_mod_cast this
    rw [abs_of_neg (by linarith)]; linarith

private theorem hat_floor (s : ℝ) : hat (s - ⌊s⌋) = 1 - (s - ⌊s⌋) := by
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  unfold hat
  rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]

private theorem hat_floor_add (s : ℝ) : hat (s - ((⌊s⌋ + 1 : ℤ) : ℝ)) = s - ⌊s⌋ := by
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  unfold hat
  push_cast
  rw [abs_of_neg (by linarith), max_eq_right (by linarith)]
  ring

theorem sum_hat (s : ℝ) : ∑ n ∈ nbr s, hat (s - n) = 1 := by
  rw [nbr, Finset.sum_pair (by omega), hat_floor, hat_floor_add]
  ring

theorem sum_hat_mul (s : ℝ) : ∑ n ∈ nbr s, hat (s - n) * n = s := by
  rw [nbr, Finset.sum_pair (by omega), hat_floor, hat_floor_add]
  push_cast
  ring

/-! ## The multilinear interpolation on `ℤ⁴` -/

/-- The weight `Π_k ĥ(s_k - z_k)` of the lattice point `z`. -/
def hatP (s : Dir → ℝ) (z : Pt ℤ) : ℝ := ∏ k, hat (s k - z k)

/-- The lattice points with a nonzero weight lie in this box. -/
def hatBox (s : Dir → ℝ) : Finset (Pt ℤ) := Fintype.piFinset fun k => nbr (s k)

theorem hatP_eq_zero {s : Dir → ℝ} {z : Pt ℤ} (hz : z ∉ hatBox s) : hatP s z = 0 := by
  simp only [hatBox, Fintype.mem_piFinset, not_forall] at hz
  obtain ⟨k, hk⟩ := hz
  exact Finset.prod_eq_zero (Finset.mem_univ k) (hat_sub_eq_zero hk)

theorem sum_hatP (s : Dir → ℝ) : ∑ z ∈ hatBox s, hatP s z = 1 := by
  unfold hatP hatBox
  rw [← Finset.prod_univ_sum (t := fun k => nbr (s k)) (f := fun k n => hat (s k - n))]
  exact Finset.prod_eq_one fun k _ => sum_hat (s k)

theorem sum_hatP_mul (s : Dir → ℝ) (j : Dir) : ∑ z ∈ hatBox s, hatP s z * z j = s j := by
  have h : ∀ z : Pt ℤ, hatP s z * z j = ∏ k, (hat (s k - z k) * if k = j then (z k : ℝ) else 1) := by
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
    rfl
  simp_rw [h]
  unfold hatBox
  rw [← Finset.prod_univ_sum (t := fun k => nbr (s k))
    (f := fun k n => hat (s k - n) * if k = j then (n : ℝ) else 1)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [Finset.prod_eq_one fun k hk => ?_]
  · simp only [mul_one]
    exact sum_hat_mul (s j)
  · simp only [if_neg (Finset.ne_of_mem_erase hk), mul_one]
    exact sum_hat (s k)

/-! ## The kernel -/

/-- The weight of `𝓘` in transport frames: `[e.2 = f.2] b⁻¹ Π_k ĥ(x_k - y_k)`, `x = b⁻¹m_e`, `y = m_f`. -/
def wI (b : ℕ) (e f : Link ℤ) : ℝ :=
  if e.2 = f.2 then (b : ℝ)⁻¹ * hatP ((fineLinkSites b).pos e - (1 / 2 : ℝ) • Pi.single f.2 1) f.1 else 0

/-- **The interpolation `𝓘`**: the coefficients of `t ↦ w_I(e,f) Υ(x,y)`. -/
def Iker (b : ℕ) (X : Lie N) : TKer N (Link ℤ) (Link ℤ) := fun n e f =>
  Taylor.tcM_Scaling n fun t => wI b e f • Upsilon X t ((fineLinkSites b).pos e) (midpt f)

theorem hatP_shift (s : Dir → ℝ) (z u : Pt ℤ) : hatP (s + ptR u) (z + u) = hatP s z := by
  unfold hatP
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, ptR]
  push_cast
  ring_nf

theorem finePos_shift {b : ℕ} (hb : b ≠ 0) (u : Pt ℤ) (e : Link ℤ) :
    (fineLinkSites b).pos ((fineLinkSites b).shift u e) = (fineLinkSites b).pos e + ptR u := by
  simp only [fineLinkSites]
  rw [Misc.midpt_shift, smul_add]
  congr 1
  funext k
  simp only [Pi.smul_apply, ptR, coarseZ, smul_eq_mul]
  push_cast
  field_simp

theorem wI_shift {b : ℕ} (hb : b ≠ 0) (u : Pt ℤ) (e f : Link ℤ) :
    wI b ((fineLinkSites b).shift u e) (linkSites.shift u f) = wI b e f := by
  unfold wI
  simp only [linkSites]
  have h : (fineLinkSites b).pos ((fineLinkSites b).shift u e) - (1 / 2 : ℝ) • Pi.single f.2 1 =
      ((fineLinkSites b).pos e - (1 / 2 : ℝ) • Pi.single f.2 1) + ptR u := by
    rw [finePos_shift hb]; abel
  have h2 : ((fineLinkSites b).shift u e).2 = e.2 := rfl
  rw [h, hatP_shift, h2]

theorem smM_wU (b : ℕ) (X : Lie N) (e f : Link ℤ) :
    Taylor.SmM fun t => wI b e f • Upsilon X t ((fineLinkSites b).pos e) (midpt f) :=
  Taylor.SmM.smul (f := fun _ => wI b e f) contDiff_const (Taylor.smM_Upsilon X _ _)

theorem jEq_eval_Iker (b : ℕ) (X : Lie N) (e f : Link ℤ) :
    SUChart.JEq (fun t => wI b e f • Upsilon X t ((fineLinkSites b).pos e) (midpt f))
      (fun t => (Iker b X).eval t e f) :=
  SUChart.jEq_eval_of (smM_wU b X e f) fun _ => rfl

theorem mag_wU (X : Lie N) (t w : ℝ) (x y : Dir → ℝ) (u : Pt ℤ) :
    magPhase X t ((u 0 : ℝ) * x 1) * (w • Upsilon X t (x + ptR u) (y + ptR u)) *
        magPhase X t (-((u 0 : ℝ) * y 1)) = w • Upsilon X t x y := by
  rw [Torus.magPhase_eq, Torus.magPhase_eq, SUChart.Upsilon_eq, SUChart.Upsilon_eq, Matrix.mul_smul,
    Matrix.smul_mul, ← SUChart.ex_add, ← SUChart.ex_add]
  congr 2
  simp only [Misc.kU, Pi.add_apply, ptR]
  ring

/-- `𝓘` commutes with the magnetic translations. -/
theorem Iker_commMagnetic {b : ℕ} (hb : b ≠ 0) (X : Lie N) :
    (Iker b X).CommMagnetic X (fineLinkSites b) linkSites := by
  intro u _ n e f α β
  have hn : (n : ℕ) ≤ 2 := by omega
  have J := ((SUChart.JEq.refl (Torus.smM_magPhase X ((u 0 : ℝ) * (fineLinkSites b).pos e 1))).mul
    (jEq_eval_Iker b X ((fineLinkSites b).shift u e) (linkSites.shift u f)).symm).mul
    (SUChart.JEq.refl (Torus.smM_magPhase X (-((u 0 : ℝ) * linkSites.pos f 1))))
  have h1 := congrFun (congrFun (J.2.2 n hn) α) β
  refine h1.trans ?_
  show Taylor.tcM_Scaling n _ α β = Taylor.tcM_Scaling n _ α β
  congr 3
  funext t
  have hf : midpt (linkSites.shift u f) = midpt f + ptR u := Misc.midpt_shift f u
  rw [wI_shift hb, finePos_shift hb, hf]
  exact mag_wU X t _ _ _ u

private theorem tcM_comm {A : LieEnd N} {M : ℝ → LieEnd N} (hM : Taylor.SmM M) (hc : ∀ t, A * M t = M t * A)
    {n : ℕ} (hn : n ≤ 2) : A * Taylor.tcM_Scaling n M = Taylor.tcM_Scaling n M * A := by
  rw [← Taylor.tcM_const_mul A hM hn, ← Taylor.tcM_mul_const hM A hn]
  congr 1
  funext t
  exact hc t

/-- `𝓘` commutes with `ad_X`. -/
theorem Iker_commColourX (b : ℕ) (X : Lie N) : (Iker b X).CommColourX X := by
  intro n e f
  refine tcM_comm (smM_wU b X e f) (fun t => ?_) (by omega)
  rw [Matrix.mul_smul, Matrix.smul_mul, SUChart.Upsilon_eq_Ex, (SUChart.commute_adMat_Ex X _).eq]

theorem hatP_neg (s : Dir → ℝ) (z : Pt ℤ) : hatP (-s) (-z) = hatP s z := by
  unfold hatP
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← hat_neg]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg]
  ring

theorem hatP_inv (x : Dir → ℝ) (i : Dir) (z : Pt ℤ) :
    hatP (-x - (1 / 2 : ℝ) • Pi.single i 1) (-z - unit i) = hatP (x - (1 / 2 : ℝ) • Pi.single i 1) z := by
  rw [← hatP_neg (x - _) z, ← hatP_shift (-(x - (1 / 2 : ℝ) • Pi.single i 1)) (-z) (-unit i)]
  congr 1
  funext k
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, ptR, unit, Pi.single_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem wI_inv (b : ℕ) (e f : Link ℤ) : wI b (linkSites.inv e) (linkSites.inv f) = wI b e f := by
  unfold wI
  simp only [linkSites, fineLinkSites, Critical.midpt_inv, smul_neg]
  split_ifs
  · rw [hatP_inv]
  · rfl

/-- `𝓘` commutes with the inversion. -/
theorem Iker_commInversion (b : ℕ) (X : Lie N) : (Iker b X).CommInversion (fineLinkSites b) linkSites := by
  intro n e f
  have hs : ((fineLinkSites b).invSign e * linkSites.invSign f) = 1 := by
    simp only [fineLinkSites, linkSites]; norm_num
  rw [hs, one_smul]
  unfold Iker
  congr 1
  funext t
  have h1 : (fineLinkSites b).pos ((fineLinkSites b).inv e) = -(fineLinkSites b).pos e := by
    simp only [fineLinkSites, linkSites, Critical.midpt_inv, smul_neg]
  have h2 : midpt (linkSites.inv f) = -midpt f := Critical.midpt_inv f
  rw [show (fineLinkSites b).inv e = linkSites.inv e from rfl, wI_inv, ← show (fineLinkSites b).inv e = linkSites.inv e
    from rfl, h1, h2, SUChart.Upsilon_eq, SUChart.Upsilon_eq]
  congr 3
  simp only [Misc.kU, Pi.neg_apply]
  ring

/-- `𝓘` has finite range. -/
theorem Iker_range (b : ℕ) (X : Lie N) : ∃ r : ℝ, ∀ n e f,
    r < enorm4 ((fineLinkSites b).pos e - linkSites.pos f) → Iker b X n e f = 0 := by
  refine ⟨2, fun n e f hr => ?_⟩
  have hw : wI b e f = 0 := by
    unfold wI
    split_ifs with h
    · refine mul_eq_zero_of_right _ ?_
      by_contra hne
      have hk : ∀ k, |(fineLinkSites b).pos e k - midpt f k| < 1 := by
        intro k
        by_contra hk
        apply hne
        refine Finset.prod_eq_zero (Finset.mem_univ k) (hat_eq_zero ?_)
        have : (fineLinkSites b).pos e k - ((1 / 2 : ℝ) • (Pi.single f.2 (1 : ℝ) : Dir → ℝ)) k - (f.1 k : ℝ) =
            (fineLinkSites b).pos e k - midpt f k := by
          simp only [midpt, Pi.add_apply, Pi.smul_apply, ptR, smul_eq_mul]; ring
        simp only [Pi.sub_apply]
        rw [this]
        exact not_lt.1 hk
      have hs : esq ((fineLinkSites b).pos e - linkSites.pos f) ≤ 4 := by
        unfold esq
        calc ∑ k, ((fineLinkSites b).pos e - linkSites.pos f) k ^ 2 ≤ ∑ _k : Dir, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have := hk k
              simp only [Pi.sub_apply, linkSites]
              nlinarith [abs_nonneg ((fineLinkSites b).pos e k - midpt f k),
                sq_abs ((fineLinkSites b).pos e k - midpt f k)]
          _ = 4 := by simp
      have : enorm4 ((fineLinkSites b).pos e - linkSites.pos f) ≤ 2 := by
        unfold enorm4
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hs
      linarith
    · rfl
  unfold Iker
  simp only [hw, zero_smul]
  by_cases hn : (n : ℕ) = 0
  · rw [hn, Taylor.tcM_zero_const]
  · exact Taylor.tcM_const_Scaling _ hn

theorem hat_affine {V : Type} [AddCommGroup V] [Module ℝ V] (s δ : Dir → ℝ) (c : V) (d : Dir → V) :
    ∑ z ∈ hatBox s, hatP s z • (c + ∑ k, ((z k : ℝ) + δ k) • d k) = c + ∑ k, (s k + δ k) • d k := by
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_smul, sum_hatP, one_smul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_hatP, sum_hatP_mul, one_mul]

theorem Iker_zero (b : ℕ) (X : Lie N) (e f : Link ℤ) : Iker b X 0 e f = wI b e f • (1 : LieEnd N) := by
  unfold Iker
  rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, Taylor.tcM_zero, Misc.Upsilon_zero]

/-- `𝓘` reproduces the affine fields at `t = 0`. -/
theorem Iker_reproduces (b : ℕ) (X : Lie N) :
    (Iker b X).ReproducesAffine (fineLinkSites b).pos (fun _ => (b : ℝ)⁻¹) Prod.snd linkSites.pos (fun _ => 1)
      Prod.snd := by
  intro c d e
  set s : Dir → ℝ := (fineLinkSites b).pos e - (1 / 2 : ℝ) • Pi.single e.2 1 with hs
  set g := affineField (N := N) linkSites.pos (fun _ => 1) Prod.snd c d
  have hterm : ∀ f, matAct (Iker b X 0 e f) (g f) = wI b e f • g f := fun f => by
    rw [Iker_zero, SUChart.matAct_smul_left, SUChart.matAct_one]
  have hsupp : ∀ f ∉ (hatBox s).image (fun z => (z, e.2)), wI b e f = 0 := by
    intro f hf
    unfold wI
    split_ifs with h
    · refine mul_eq_zero_of_right _ (hatP_eq_zero fun hz => hf ?_)
      refine Finset.mem_image.2 ⟨f.1, ?_, by rw [h]⟩
      rw [hs, h]
      exact hz
    · rfl
  refine ⟨?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := (hatBox s).image (fun z => (z, e.2))) fun f hf => ?_
    rw [hterm, hsupp f hf, zero_smul, norm_zero]
  · unfold TKer.apply
    simp_rw [hterm]
    rw [tsum_eq_sum (s := (hatBox s).image (fun z => (z, e.2))) fun f hf => by rw [hsupp f hf, zero_smul],
      Finset.sum_image fun z _ z' _ h => (Prod.ext_iff.1 h).1]
    have hw : ∀ z, wI b e (z, e.2) = (b : ℝ)⁻¹ * hatP s z := fun z => by
      unfold wI; rw [if_pos rfl]
    simp_rw [hw]
    have hg : ∀ z : Pt ℤ, g (z, e.2) =
        d 0 e.2 - d 0 e.2 + (c e.2 + ∑ k, ((z k : ℝ) + ((1 / 2 : ℝ) • Pi.single e.2 (1 : ℝ)) k) • d k e.2) := by
      intro z
      simp only [g, affineField, linkSites, midpt, one_smul, sub_self, zero_add, Pi.add_apply, ptR]
    simp_rw [hg, sub_self, zero_add, mul_smul, ← Finset.smul_sum, hat_affine]
    simp only [affineField, hs, Pi.sub_apply, sub_add_cancel]

/-- **Clause (5): an interpolation exists.** -/
theorem exists_interp {ε : ℝ} (K : Construction N ε) (X : Lie N) : ∃ I, IsInterp K X I := by
  have hb : K.b ≠ 0 := by have := K.three_le_b; omega
  exact ⟨Iker K.b X, Iker_range K.b X, Iker_commMagnetic hb X, Iker_commColourX K.b X,
    Iker_commInversion K.b X, Iker_reproduces K.b X⟩

end YMFlow.M3.Proofs.Joint
