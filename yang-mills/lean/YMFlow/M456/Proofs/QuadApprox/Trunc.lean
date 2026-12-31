module

public import YMFlow.M456.Proofs.QuadApprox.W0conj
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Torus.Torus01

/-!
# l.quadapprox, helper: restriction to `Y_R` and the tails

`restrS R s` is `s` on pairs of links of `Y_R` and `0` elsewhere. Sums of absolute values are handled in
`ℝ≥0∞`: `Σ|𝒲₀^* t 𝒲₀| ≤ 4 Σ|t|(1+|f|)(1+|f'|)` (`sW0_abs_le`), `Σ|𝒦u| ≤ 2S Σ|u|` (`sK_abs_le`), the
polynomial weights `(1+|f|)(1+|f'|)` are bounded by `exp(ν' max|·|)` and by `16 (1 + max|·|)¹²`, and a pair
outside `Y_R × Y_R` has `max|·| ≥ R`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow YMFlow.Lib.OneStep

variable {N : ℕ}

/-! ## Real and extended sums -/

theorem tsum_le_of_ofReal {ι : Type} {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑' i, ENNReal.ofReal (g i) ≤ ENNReal.ofReal B) : ∑' i, g i ≤ B := by
  have hs := (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).congr
    fun i => ENNReal.toReal_ofReal (hg i)
  rw [← ENNReal.ofReal_tsum_of_nonneg hg hs] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h

/-! ## Weights -/

/-- `max(|e|, |e'|)` for a pair of links, `|·|` the distance of the initial point from `0`. -/
def pmax (ff : Link ℤ × Link ℤ) : ℝ := max (pdist ff.1.1 0 : ℝ) (pdist ff.2.1 0 : ℝ)

/-- The polynomial weight `(1+|f|)(1+|f'|)`. -/
def wt (ff : Link ℤ × Link ℤ) : ℝ := (1 + nrm ff.1.1) * (1 + nrm ff.2.1)

theorem wt_nonneg (ff : Link ℤ × Link ℤ) : 0 ≤ wt ff := by
  have := nrm_nonneg ff.1.1; have := nrm_nonneg ff.2.1
  unfold wt; positivity

theorem pmax_nonneg (ff : Link ℤ × Link ℤ) : 0 ≤ pmax ff :=
  le_max_of_le_left (Nat.cast_nonneg _)

theorem wt_le_sq (ff : Link ℤ × Link ℤ) : wt ff ≤ (1 + 4 * pmax ff) ^ 2 := by
  have h1 : nrm ff.1.1 ≤ 4 * pmax ff :=
    (Lib.Misc.sum_abs_le ff.1.1).trans (by unfold pmax; linarith [le_max_left (pdist ff.1.1 0 : ℝ) (pdist ff.2.1 0)])
  have h2 : nrm ff.2.1 ≤ 4 * pmax ff :=
    (Lib.Misc.sum_abs_le ff.2.1).trans (by unfold pmax; linarith [le_max_right (pdist ff.1.1 0 : ℝ) (pdist ff.2.1 0)])
  have := nrm_nonneg ff.1.1; have := nrm_nonneg ff.2.1
  unfold wt
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [pmax_nonneg ff])

theorem wt_le_exp {ν : ℝ} (hν : 0 < ν) (ff : Link ℤ × Link ℤ) :
    wt ff ≤ (1 + 8 / ν + 32 / ν ^ 2) * Real.exp (ν * pmax ff) := by
  obtain ⟨M, hMd⟩ : ∃ M, M = pmax ff := ⟨_, rfl⟩
  have hM : 0 ≤ M := hMd ▸ pmax_nonneg ff
  have hsq := wt_le_sq ff
  rw [← hMd] at hsq ⊢
  have he := Real.quadratic_le_exp_of_nonneg (mul_nonneg hν.le hM)
  refine hsq.trans ?_
  have hK : 0 ≤ 1 + 8 / ν + 32 / ν ^ 2 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hK)
  have e1 : 8 / ν * (ν * M) = 8 * M := by field_simp
  have e2 : 32 / ν ^ 2 * ((ν * M) ^ 2 / 2) = 16 * M ^ 2 := by field_simp; ring
  have key : (1 + 8 / ν + 32 / ν ^ 2) * (1 + ν * M + (ν * M) ^ 2 / 2) =
      (1 + 8 / ν * (ν * M) + 32 / ν ^ 2 * ((ν * M) ^ 2 / 2)) +
        (ν * M + (ν * M) ^ 2 / 2 + 8 / ν + 8 / ν * ((ν * M) ^ 2 / 2) + 32 / ν ^ 2 + 32 / ν ^ 2 * (ν * M)) := by
    ring
  rw [key, e1, e2]
  have : 0 ≤ ν * M + (ν * M) ^ 2 / 2 + 8 / ν + 8 / ν * ((ν * M) ^ 2 / 2) + 32 / ν ^ 2 + 32 / ν ^ 2 * (ν * M) := by
    positivity
  nlinarith

theorem wt_le_pow (ff : Link ℤ × Link ℤ) : wt ff ≤ 16 * (1 + pmax ff) ^ 12 := by
  have hM := pmax_nonneg ff
  refine (wt_le_sq ff).trans ?_
  have h1 : (1 + 4 * pmax ff) ^ 2 ≤ 16 * (1 + pmax ff) ^ 2 := by nlinarith
  have h2 : (1 + pmax ff) ^ 2 ≤ (1 + pmax ff) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

/-! ## Restriction to the box -/

/-- `s` restricted to pairs of links of `Y_R`. -/
def restrS (R : ℕ) (s : Link ℤ → Link ℤ → ℝ) : Link ℤ → Link ℤ → ℝ := by
  classical exact fun e e' => if InBox R e ∧ InBox R e' then s e e' else 0

theorem le_pdist_of_not_inBox {R : ℕ} {e : Link ℤ} (h : ¬ InBox R e) : (R : ℝ) ≤ pdist e.1 0 := by
  by_contra hlt
  push Not at hlt
  have hlt' : (pdist e.1 0 : ℤ) < R := by exact_mod_cast hlt
  have hb : ∀ a, |e.1 a| ≤ (pdist e.1 0 : ℤ) := fun a => by
    have := Lib.LatticeSym.natAbs_le_pdist e.1 0 a
    simp only [Pi.zero_apply, sub_zero] at this
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  refine h ⟨fun a => ?_, fun a => ?_⟩
  · have := hb a
    simp only [Pi.zero_apply, sub_zero]
    rw [abs_le] at this ⊢; constructor <;> omega
  · have := hb a
    simp only [Pi.zero_apply, sub_zero, Link.tgt, Pi.add_apply, unit, Pi.single_apply]
    rw [abs_le] at this ⊢
    split_ifs <;> constructor <;> omega

theorem restrS_apply_of_not {R : ℕ} {s : Link ℤ → Link ℤ → ℝ} {ff : Link ℤ × Link ℤ}
    (h : s ff.1 ff.2 - restrS R s ff.1 ff.2 ≠ 0) : (R : ℝ) ≤ pmax ff := by
  unfold restrS at h
  split_ifs at h with hb
  · simp at h
  · rw [not_and_or] at hb
    rcases hb with hb | hb
    · exact (le_pdist_of_not_inBox hb).trans (le_max_left _ _)
    · exact (le_pdist_of_not_inBox hb).trans (le_max_right _ _)

theorem abs_restrS_le (R : ℕ) (s : Link ℤ → Link ℤ → ℝ) (e e' : Link ℤ) : |restrS R s e e'| ≤ |s e e'| := by
  unfold restrS
  split_ifs <;> simp

theorem restrS_symm {R : ℕ} {s : Link ℤ → Link ℤ → ℝ} (hs : ∀ e e', s e e' = s e' e) (e e' : Link ℤ) :
    restrS R s e e' = restrS R s e' e := by
  unfold restrS
  by_cases h : InBox R e ∧ InBox R e'
  · rw [if_pos h, if_pos h.symm, hs]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

theorem restrS_supp {R : ℕ} {s : Link ℤ → Link ℤ → ℝ} {e e' : Link ℤ} (h : restrS R s e e' ≠ 0) :
    InBox R e ∧ InBox R e' := by
  unfold restrS at h
  split_ifs at h with hb
  · exact hb
  · exact absurd rfl h

/-- The links with initial point in `[-R, R]⁴`. -/
def boxL (R : ℕ) : Finset (Link ℤ) := Lib.Torus.cubeN R ×ˢ Finset.univ

theorem mem_boxL {R : ℕ} {e : Link ℤ} (h : InBox R e) : e ∈ boxL R := by
  refine Finset.mem_product.2 ⟨mem_cubeF_of_le fun a => ?_, Finset.mem_univ _⟩
  have := h.1 a
  simp only [Pi.zero_apply, sub_zero] at this
  rw [Int.abs_eq_natAbs] at this
  omega

theorem suppS_restrS (R : ℕ) (s : Link ℤ → Link ℤ → ℝ) : SuppS (boxL R) (restrS R s) := fun _ _ h =>
  ⟨mem_boxL (restrS_supp h).1, mem_boxL (restrS_supp h).2⟩

theorem suppS_sW0_restrS (R : ℕ) (s : Link ℤ → Link ℤ → ℝ) : SuppS (boxL R) (sW0 (restrS R s)) :=
  fun _ _ h => have h' := sW0_supp (fun _ _ => restrS_supp) h; ⟨mem_boxL h'.1, mem_boxL h'.2⟩

theorem summable_of_suppS {S : Finset (Link ℤ)} {s : Link ℤ → Link ℤ → ℝ} (hs : SuppS S s)
    (w : Link ℤ × Link ℤ → ℝ) : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2| * w ff := by
  refine summable_of_hasFiniteSupport ((S ×ˢ S).finite_toSet.subset fun ff hff => ?_)
  simp only [Function.mem_support] at hff
  have h1 : s ff.1 ff.2 ≠ 0 := fun h0 => hff (by rw [h0, abs_zero, zero_mul])
  exact Finset.mem_coe.2 (Finset.mem_product.2 (hs _ _ h1))

/-! ## `Σ|𝒲₀^* t 𝒲₀|` and `Σ|𝒦u|` -/

theorem tsum_ofReal_abs_W0_le (f : Link ℤ) :
    ∑' e, ENNReal.ofReal |W0Kern f e| ≤ ENNReal.ofReal (2 * nrm f.1 + 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (summable_abs_W0 f)]
  refine ENNReal.ofReal_le_ofReal ((tsum_abs_W0_le f).trans ?_)
  have h2 := length_loopL_le f.1 f.2
  have : ((loopL f.1 f.2).length : ℝ) ≤ ((2 * ∑ a : Dir, (f.1 a).natAbs + 2 : ℕ) : ℝ) := by exact_mod_cast h2
  refine this.trans (le_of_eq ?_)
  push_cast
  unfold nrm
  congr 2
  exact Finset.sum_congr rfl fun a _ => by rw [Nat.cast_natAbs, Int.cast_abs]

theorem sW0_abs_le {t : Link ℤ → Link ℤ → ℝ} :
    ∑' ee : Link ℤ × Link ℤ, ENNReal.ofReal |sW0 t ee.1 ee.2| ≤
      4 * ∑' ff : Link ℤ × Link ℤ, ENNReal.ofReal (|t ff.1 ff.2| * wt ff) := by
  have h1 : ∀ ee : Link ℤ × Link ℤ, ENNReal.ofReal |sW0 t ee.1 ee.2| ≤
      ∑' ff : Link ℤ × Link ℤ, ENNReal.ofReal |W0Kern ff.1 ee.1| * ENNReal.ofReal |t ff.1 ff.2| *
        ENNReal.ofReal |W0Kern ff.2 ee.2| := fun ee => by
    refine (Lib.Resolvent.ofReal_abs_tsum_le _).trans (le_of_eq (tsum_congr fun ff => ?_))
    rw [abs_mul, abs_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_comm]
  have h2 : ∀ ff : Link ℤ × Link ℤ, ∑' ee : Link ℤ × Link ℤ, ENNReal.ofReal |W0Kern ff.1 ee.1| *
      ENNReal.ofReal |t ff.1 ff.2| * ENNReal.ofReal |W0Kern ff.2 ee.2| ≤
      4 * ENNReal.ofReal (|t ff.1 ff.2| * wt ff) := fun ff => by
    rw [ENNReal.tsum_prod']
    have : ∀ e : Link ℤ, ∑' e' : Link ℤ, ENNReal.ofReal |W0Kern ff.1 e| * ENNReal.ofReal |t ff.1 ff.2| *
        ENNReal.ofReal |W0Kern ff.2 e'| = ENNReal.ofReal |W0Kern ff.1 e| * ENNReal.ofReal |t ff.1 ff.2| *
        ∑' e' : Link ℤ, ENNReal.ofReal |W0Kern ff.2 e'| := fun e => ENNReal.tsum_mul_left
    simp_rw [this]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
    calc (∑' e, ENNReal.ofReal |W0Kern ff.1 e|) * ENNReal.ofReal |t ff.1 ff.2| *
          ∑' e', ENNReal.ofReal |W0Kern ff.2 e'|
        ≤ ENNReal.ofReal (2 * nrm ff.1.1 + 2) * ENNReal.ofReal |t ff.1 ff.2| *
            ENNReal.ofReal (2 * nrm ff.2.1 + 2) := by
          gcongr
          · exact tsum_ofReal_abs_W0_le _
          · exact tsum_ofReal_abs_W0_le _
      _ = 4 * ENNReal.ofReal (|t ff.1 ff.2| * wt ff) := by
          have := nrm_nonneg ff.1.1; have := nrm_nonneg ff.2.1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          unfold wt; ring
  refine (ENNReal.tsum_le_tsum h2).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left]

variable {K : Kern}

theorem sK_abs_le (hKs : K.IsSymm) {S : ℝ} (hK : Lib.Misc.RowB K S) (u : Link ℤ → Link ℤ → ℝ) :
    ∑' ee : Link ℤ × Link ℤ, ENNReal.ofReal |sK K u ee.1 ee.2| ≤
      2 * ENNReal.ofReal S * ∑' ff : Link ℤ × Link ℤ, ENNReal.ofReal |u ff.1 ff.2| := by
  have hcol : ∀ f, ∑' e, ENNReal.ofReal |K e f| ≤ ENNReal.ofReal S := fun f => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) ((Lib.Misc.RowB K S |> fun _ => (hK f).1).congr
      fun e => by rw [hKs])]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (tsum_congr fun e => by rw [hKs]) (hK f).2)
  have hrow : ∀ e, ∑' f, ENNReal.ofReal |K e f| ≤ ENNReal.ofReal S := fun e => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (hK e).1]
    exact ENNReal.ofReal_le_ofReal (hK e).2
  have h1 : ∀ ee : Link ℤ × Link ℤ, ENNReal.ofReal |sK K u ee.1 ee.2| ≤
      (∑' f, ENNReal.ofReal |K ee.1 f| * ENNReal.ofReal |u f ee.2|) +
        ∑' f, ENNReal.ofReal |u ee.1 f| * ENNReal.ofReal |K f ee.2| := fun ee => by
    unfold sK
    refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine add_le_add ((Lib.Resolvent.ofReal_abs_tsum_le _).trans (le_of_eq (tsum_congr fun f => ?_)))
      ((Lib.Resolvent.ofReal_abs_tsum_le _).trans (le_of_eq (tsum_congr fun f => ?_)))
    · rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    · rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add, two_mul, add_mul]
  refine add_le_add ?_ ?_
  · calc ∑' ee : Link ℤ × Link ℤ, ∑' f, ENNReal.ofReal |K ee.1 f| * ENNReal.ofReal |u f ee.2|
        = ∑' e', ∑' f, (∑' e, ENNReal.ofReal |K e f|) * ENNReal.ofReal |u f e'| := by
          rw [ENNReal.tsum_prod' (f := fun ee : Link ℤ × Link ℤ =>
            ∑' f, ENNReal.ofReal |K ee.1 f| * ENNReal.ofReal |u f ee.2|), ENNReal.tsum_comm]
          refine tsum_congr fun e' => ?_
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun f => by dsimp only; exact ENNReal.tsum_mul_right
      _ ≤ ∑' e', ∑' f, ENNReal.ofReal S * ENNReal.ofReal |u f e'| :=
          ENNReal.tsum_le_tsum fun e' => ENNReal.tsum_le_tsum fun f => mul_le_mul_left (hcol f) _
      _ = ENNReal.ofReal S * ∑' ff : Link ℤ × Link ℤ, ENNReal.ofReal |u ff.1 ff.2| := by
          rw [ENNReal.tsum_prod' (f := fun ff : Link ℤ × Link ℤ => ENNReal.ofReal |u ff.1 ff.2|),
            ← ENNReal.tsum_mul_left, ENNReal.tsum_comm]
          exact tsum_congr fun f => ENNReal.tsum_mul_left
  · calc ∑' ee : Link ℤ × Link ℤ, ∑' f, ENNReal.ofReal |u ee.1 f| * ENNReal.ofReal |K f ee.2|
        = ∑' e, ∑' f, ENNReal.ofReal |u e f| * ∑' e', ENNReal.ofReal |K f e'| := by
          rw [ENNReal.tsum_prod' (f := fun ee : Link ℤ × Link ℤ =>
            ∑' f, ENNReal.ofReal |u ee.1 f| * ENNReal.ofReal |K f ee.2|)]
          refine tsum_congr fun e => ?_
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun f => by dsimp only; exact ENNReal.tsum_mul_left
      _ ≤ ∑' e, ∑' f, ENNReal.ofReal S * ENNReal.ofReal |u e f| :=
          ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun f => by
            rw [mul_comm]; exact mul_le_mul_left (hrow f) _
      _ = ENNReal.ofReal S * ∑' ff : Link ℤ × Link ℤ, ENNReal.ofReal |u ff.1 ff.2| := by
          rw [ENNReal.tsum_prod' (f := fun ff : Link ℤ × Link ℤ => ENNReal.ofReal |u ff.1 ff.2|),
            ← ENNReal.tsum_mul_left]
          exact tsum_congr fun e => ENNReal.tsum_mul_left

end YMFlow.M456.Proofs.QuadApprox
