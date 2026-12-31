module

public import SigmaModel.Proofs.Cal.ReverseMGF.Reveal
public import SigmaModel.Proofs.Cal.ReverseMGF.Variation
public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Ends.ChordSearch.TorusExpSum
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Hist.Log.Tools

/-!
# The residual field revealed block by block, for `CalReverseMGF` (P2:L4756–4777)

A pinned family for a law of fields: for every set of free blocks a disintegrating kernel, whose
laws at admissible assignments stay admissible and satisfy the one site total variation bound of
`CalPinnedOneSite`. For window functions whose dependence on distant blocks decays, revealing one
block changes the conditional mean by a sum of exponentials of the distances to the windows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReverseMGF

open Compact Cal

variable {g : Grid} {n : ℕ}

/-- The values of a field at the fixed sites of the free blocks `B`. -/
def fixedRead (B : Finset g.Y) (q : Config g.X n) : Config (fixedSites g B) n :=
  fun x => q x.val

theorem measurable_fixedRead (B : Finset g.Y) :
    Measurable (fixedRead (g := g) (n := n) B) :=
  Measurable.of_eval fun x : fixedSites g B => measurable_pi_apply x.val

/-- The residual chords to the centres are at most `2σ`. -/
def Admissible (c : Config g.X n) (σ : ℝ) (q : Config g.X n) : Prop :=
  ∀ x, ‖(q x : Amb n) - (c x : Amb n)‖ ≤ 2*σ

/-- Admissibility of an assignment to the fixed sites. -/
def AdmissibleAt (B : Finset g.Y) (c : Config g.X n) (σ : ℝ)
    (a : Config (fixedSites g B) n) : Prop :=
  ∀ x : fixedSites g B, ‖(a x : Amb n) - (c x.val : Amb n)‖ ≤ 2*σ

theorem mem_fixedSites {B : Finset g.Y} {x : g.X} : x ∈ fixedSites g B ↔ g.index x ∉ B := by
  simp [fixedSites, freeSites]

/-- The pinned laws of a field law, for every set of free blocks. -/
structure Pinning (ν : Measure (Config g.X n)) (c : Config g.X n) (σ κ c₀ : ℝ) where
  kernel : ∀ B : Finset g.Y, Kernel (Config (fixedSites g B) n) (Config g.X n)
  markov : ∀ B, IsMarkovKernel (kernel B)
  dis : ∀ B, ν.map (fun q => (fixedRead B q, q)) = (ν.map (fixedRead B)) ⊗ₘ kernel B
  support : ∀ B a, AdmissibleAt B c σ a →
    ∀ᵐ q ∂kernel B a, fixedRead B q = a ∧ Admissible c σ q
  law : ∀ᵐ q ∂ν, Admissible c σ q
  variation : ∀ B A : Finset g.Y, A.Nonempty → A ⊆ B →
    ∀ a a' : Config (fixedSites g B) n, AdmissibleAt B c σ a → AdmissibleAt B c σ a' →
    ∀ z : fixedSites g B, (∀ w, w ≠ z → a w = a' w) →
    let free := fun q : Config g.X n => fun x : freeSites g A => q x.val
    (Bg.tv ((kernel B a).map free) ((kernel B a').map free)).toReal ≤
      κ * ∑ y ∈ A, Real.exp (-c₀ * siteDist y (g.index z.val))

section Oscillation

variable {ν : Measure (Config g.X n)} {c : Config g.X n} {σ κ c₀ : ℝ}
  (p : Pinning ν c σ κ c₀)

/-- Changing the assignment on one block changes the mean of a function of the free sites of `T`
by at most the sum of the variation bounds of the sites of the block. -/
theorem abs_block_change_le (hg : g.Legal) (hκ : 0 ≤ κ) (hc₀ : 0 ≤ c₀) (B : Finset g.Y)
    (y : g.Y) (T : Finset g.Y) (hT : T ⊆ B) (δ : ℝ)
    (hδ : ∀ z ∈ T, δ ≤ siteDist z y)
    (a a' : Config (fixedSites g B) n) (ha : AdmissibleAt B c σ a)
    (ha' : AdmissibleAt B c σ a') (hag : ∀ x : fixedSites g B, g.index x.val ≠ y → a x = a' x)
    (H : Config (freeSites g T) n → ℝ) (hH : Measurable H) (hH1 : ∀ u, abs (H u) ≤ 1) :
    abs ((∫ q, H (fun x => q x.val) ∂p.kernel B a) -
        ∫ q, H (fun x => q x.val) ∂p.kernel B a') ≤
      (g.L+1 : ℝ)^2 * (2 * (κ * T.card * Real.exp (-c₀ * δ))) := by
  classical
  have := p.markov B
  let free := fun q : Config g.X n => fun x : freeSites g T => q x.val
  have hfree : Measurable free :=
    Measurable.of_eval fun x : freeSites g T => measurable_pi_apply x.val
  let I : Config (fixedSites g B) n → ℝ := fun b => ∫ q, H (free q) ∂p.kernel B b
  let mix : Finset (fixedSites g B) → Config (fixedSites g B) n :=
    fun U w => if w ∈ U then a' w else a w
  have hadm : ∀ U, AdmissibleAt B c σ (mix U) := by
    intro U w
    simp only [mix]
    split
    · exact ha' w
    · exact ha w
  let β : ℝ := 2 * (κ * T.card * Real.exp (-c₀ * δ))
  have hβ : 0 ≤ β := by positivity
  have hstep : ∀ (b b' : Config (fixedSites g B) n), AdmissibleAt B c σ b →
      AdmissibleAt B c σ b' → ∀ z : fixedSites g B, g.index z.val = y →
      (∀ w, w ≠ z → b w = b' w) → abs (I b - I b') ≤ β := by
    intro b b' hb hb' z hz hbb
    have hI : ∀ b, I b = ∫ u, H u ∂(p.kernel B b).map free := fun b =>
      (integral_map hfree.aemeasurable hH.aestronglyMeasurable).symm
    rw [hI b, hI b']
    rcases T.eq_empty_or_nonempty with rfl | hne
    · have : IsEmpty (freeSites g (∅ : Finset g.Y)) :=
        ⟨fun x => by simpa [freeSites] using x.2⟩
      have hconst : ∀ u, H u = H isEmptyElim := fun u => by
        congr 1
        exact Subsingleton.elim _ _
      simp only [hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero]
      exact hβ
    · have htv := p.variation B T hne hT b b' hb hb' z hbb
      refine (abs_integral_sub_le_tv _ _ H hH hH1).trans ?_
      refine mul_le_mul_of_nonneg_left (htv.trans ?_) zero_le_two
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      refine (Finset.sum_le_card_nsmul T _ (Real.exp (-c₀ * δ)) fun w hw => ?_).trans
        (le_of_eq (nsmul_eq_mul _ _))
      rw [hz]
      exact Real.exp_le_exp.mpr (by nlinarith [hδ w hw])
  let S : Finset (fixedSites g B) := Finset.univ.filter fun w => g.index w.val = y
  have hind : ∀ U ⊆ S, abs (I a - I (mix U)) ≤ U.card * β := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      have h0 : mix ∅ = a := by funext w; simp [mix]
      simp [h0]
    | insert z U hz ih =>
      intro hsub
      have hzy : g.index z.val = y :=
        (Finset.mem_filter.mp (hsub (Finset.mem_insert_self _ _))).2
      have h1 := hstep (mix U) (mix (insert z U)) (hadm _) (hadm _) z hzy
        (fun w hw => by simp [mix, hw])
      have h2 := ih ((Finset.subset_insert _ _).trans hsub)
      rw [Finset.card_insert_of_notMem hz]
      push_cast
      rw [add_one_mul]
      refine (abs_sub_le _ (I (mix U)) _).trans (add_le_add h2 h1)
  have hall : mix S = a' := by
    funext w
    by_cases hw : w ∈ S
    · simp [mix, hw]
    · simp only [mix, hw, ite_false]
      exact hag w fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hcard : S.card ≤ (g.L+1)^2 := by
    refine le_trans ?_ (CompactMargins.block_card g hg y)
    refine Finset.card_le_card_of_injOn (fun w => w.val) (fun w hw => ?_)
      (Subtype.val_injective.injOn)
    simp only [Grid.block, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact (Finset.mem_filter.mp hw).2
  have h := hind S Finset.Subset.rfl
  rw [hall] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hβ)
  exact_mod_cast hcard

end Oscillation

/-- The distance from a set of blocks to a block. -/
def blockDist (A : Finset g.Y) (hA : A.Nonempty) (y : g.Y) : ℕ :=
  A.inf' hA fun z => siteDist z y

section Window

variable {ν : Measure (Config g.X n)} {c : Config g.X n} {σ κ c₀ : ℝ}
  (p : Pinning ν c σ κ c₀)

/-- The size of the change of the mean of one window function when a block is revealed. -/
noncomputable def windowRate (v c₀ : ℝ) : ℝ := min (v/2) (min (c₀/4) (1/2))

/-- The prefactor of the change of the mean of one window function. -/
noncomputable def windowFactor (L N : ℕ) (E v κ K₁ : ℝ) : ℝ :=
  2 + 2*E*N*Real.exp (v/2) + 2*κ*(L+1 : ℝ)^2*N*K₁

theorem abs_window_change_le (hg : g.Legal) (hκ : 0 ≤ κ) (hc₀ : 0 < c₀) {E v K₁ : ℝ}
    (hE : 0 ≤ E) (hv : 0 < v) (hK₁ : 0 ≤ K₁)
    (hsq : ∀ δ : ℕ, 1 ≤ δ → ((δ : ℝ)+1)^2 ≤ K₁ * Real.exp (c₀/4*δ))
    {N : ℕ} (A : Finset g.Y) (hA : A.Nonempty) (hAN : A.card ≤ N)
    (f : Config g.X n → ℝ) (hf : Measurable f) (hf1 : ∀ q, abs (f q) ≤ 1)
    (hloc : ∀ (l : ℕ) (q q' : Config g.X n), Admissible c σ q → Admissible c σ q' →
      (∀ x, g.index x ∈ Compact.neighbourhood A l → q x = q' x) →
      abs (f q - f q') ≤ E * A.card * Real.exp (-v*l))
    (B : Finset g.Y) (y : g.Y)
    (a a' : Config (fixedSites g (B.erase y)) n) (ha : AdmissibleAt (B.erase y) c σ a)
    (ha' : AdmissibleAt (B.erase y) c σ a')
    (hag : ∀ x : fixedSites g (B.erase y), g.index x.val ∉ B → a x = a' x) :
    abs ((∫ q, f q ∂p.kernel (B.erase y) a) - ∫ q, f q ∂p.kernel (B.erase y) a') ≤
      windowFactor g.L N E v κ K₁ * Real.exp (-windowRate v c₀ * blockDist A hA y) := by
  classical
  have := p.markov (B.erase y)
  have hint : ∀ (μ : Measure (Config g.X n)) [IsProbabilityMeasure μ], Integrable f μ :=
    fun μ _ => Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hf1 q)
  have hbound : ∀ (μ : Measure (Config g.X n)) [IsProbabilityMeasure μ],
      abs (∫ q, f q ∂μ) ≤ 1 := fun μ _ => by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1)
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hf1 q)
    simpa using h
  set δ := blockDist A hA y with hδdef
  have hM : 2 ≤ windowFactor g.L N E v κ K₁ := by
    unfold windowFactor
    have h1 : 0 ≤ 2*E*N*Real.exp (v/2) := by positivity
    have h2 : 0 ≤ 2*κ*(g.L+1 : ℝ)^2*N*K₁ := by positivity
    linarith
  rcases Nat.eq_zero_or_pos δ with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    refine (abs_sub _ _).trans ?_
    linarith [hbound (p.kernel (B.erase y) a), hbound (p.kernel (B.erase y) a')]
  let l := δ/2
  let U := Compact.neighbourhood A l
  let T := (B.erase y).filter fun z => z ∈ U
  have hfar : ∀ z ∈ A, δ ≤ siteDist z y := fun z hz => Finset.inf'_le _ hz
  have hyU : y ∉ U := by
    intro h
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.mp h).2
    rw [Bg.PathGeometry.dist_comm] at hd
    have := hfar z hz
    dsimp only [l] at hd
    omega
  let mix : Config g.X n → Config g.X n := fun q x => if g.index x ∈ U then q x else c x
  have hmixm : Measurable mix := by
    refine Measurable.of_eval fun x => ?_
    by_cases h : g.index x ∈ U
    · simp only [mix, h, ite_true]; exact measurable_pi_apply x
    · simp only [mix, h, ite_false]; exact measurable_const
  have hmix : ∀ q, Admissible c σ q → abs (f q - f (mix q)) ≤ E * N * Real.exp (-v*l) := by
    intro q hq
    have hq' : Admissible c σ (mix q) := by
      intro x
      by_cases h : g.index x ∈ U
      · simp only [mix, h, ite_true]; exact hq x
      · simp only [mix, h, ite_false, sub_self, norm_zero]
        exact (norm_nonneg _).trans (hq x)
    refine (hloc l q (mix q) hq hq' fun x hx => by simp [mix, U, hx]).trans ?_
    gcongr
  have hfixed : ∀ x : g.X, g.index x ∈ U → g.index x ∉ T → x ∈ fixedSites g (B.erase y) := by
    intro x hxU hxT
    exact mem_fixedSites.mpr fun h => hxT (Finset.mem_filter.mpr ⟨h, hxU⟩)
  let G : Config (freeSites g T) n → Config g.X n := fun u x =>
    if h : g.index x ∈ T then u ⟨x, by simp [freeSites, h]⟩
    else if h2 : g.index x ∈ U then a ⟨x, hfixed x h2 h⟩ else c x
  have hGm : Measurable G := by
    refine Measurable.of_eval fun x => ?_
    by_cases h : g.index x ∈ T
    · simp only [G, h, dite_true]; exact measurable_pi_apply _
    · by_cases h2 : g.index x ∈ U
      · simp only [G, h, dite_false, h2, dite_true]; exact measurable_const
      · simp only [G, h, dite_false, h2]; exact measurable_const
  let H : Config (freeSites g T) n → ℝ := fun u => f (G u)
  have hHm : Measurable H := hf.comp hGm
  let free := fun q : Config g.X n => fun x : freeSites g T => q x.val
  have hfree : Measurable free :=
    Measurable.of_eval fun x : freeSites g T => measurable_pi_apply x.val
  have happrox : ∀ b : Config (fixedSites g (B.erase y)) n,
      AdmissibleAt (B.erase y) c σ b →
      (∀ x : fixedSites g (B.erase y), g.index x.val ∈ U → a x = b x) →
      abs ((∫ q, f q ∂p.kernel (B.erase y) b) - ∫ q, H (free q) ∂p.kernel (B.erase y) b) ≤
        E * N * Real.exp (-v*l) := by
    intro b hb hab
    have hae : ∀ᵐ q ∂p.kernel (B.erase y) b,
        ‖f q - H (free q)‖ ≤ E * N * Real.exp (-v*l) := by
      filter_upwards [p.support _ b hb] with q hq
      have heq : G (free q) = mix q := by
        funext x
        by_cases h : g.index x ∈ T
        · simp only [G, h, dite_true, mix, (Finset.mem_filter.mp h).2, ite_true, free]
        · by_cases h2 : g.index x ∈ U
          · simp only [G, h, dite_false, h2, dite_true, mix, ite_true]
            rw [hab ⟨x, hfixed x h2 h⟩ h2, ← hq.1]
            rfl
          · simp only [G, h, dite_false, h2, mix, ite_false]
      rw [Real.norm_eq_abs]
      simp only [H, heq]
      exact hmix q hq.2
    have hHint : Integrable (fun q => H (free q)) (p.kernel (B.erase y) b) :=
      Integrable.of_bound (hHm.comp hfree).aestronglyMeasurable 1
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hf1 _)
    rw [← integral_sub (hint _) hHint, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const hae).trans (le_of_eq ?_)
    simp
  have h1 := happrox a ha fun _ _ => rfl
  have h2 := happrox a' ha' fun x hx => by
    refine hag x fun hB => ?_
    have hne : g.index x.val ≠ y := fun h => hyU (h ▸ hx)
    exact mem_fixedSites.mp x.2 (Finset.mem_erase.mpr ⟨hne, hB⟩)
  have hdist : ∀ z ∈ T, (δ : ℝ)/2 ≤ siteDist z y := by
    intro z hz
    obtain ⟨w, hw, hd⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2
    have h3 := Bg.PathGeometry.dist_triangle w z y
    rw [Bg.PathGeometry.dist_comm w z] at h3
    have h4 := hfar w hw
    have h5 : δ ≤ 2 * siteDist z y := by dsimp only [l] at hd; omega
    have : (δ : ℝ) ≤ 2 * siteDist z y := by exact_mod_cast h5
    linarith
  have h3 := abs_block_change_le p hg hκ hc₀.le (B.erase y) y
    T (Finset.filter_subset _ _) ((δ : ℝ)/2) hdist
    a a' ha ha' (fun x hx => hag x fun hB => mem_fixedSites.mp x.2
      (Finset.mem_erase.mpr ⟨hx, hB⟩)) H hHm (fun u => hf1 _)
  have hTcard : (T.card : ℝ) ≤ N * ((δ : ℝ)+1)^2 := by
    have h4 : T.card ≤ A.card * (2*l+1)^2 := by
      refine le_trans (Finset.card_le_card fun z hz => ?_) (HistLog.card_neighbourhood_le A l)
      exact (Finset.mem_filter.mp hz).2
    have h5 : T.card ≤ N * (δ+1)^2 :=
      h4.trans (Nat.mul_le_mul hAN (Nat.pow_le_pow_left (by dsimp only [l]; omega) 2))
    exact_mod_cast h5
  have hvar : (g.L+1 : ℝ)^2 * (2 * (κ * T.card * Real.exp (-c₀ * ((δ : ℝ)/2)))) ≤
      2*κ*(g.L+1 : ℝ)^2*N*K₁ * Real.exp (-(c₀/4) * δ) := by
    have h6 : (T.card : ℝ) ≤ N * (K₁ * Real.exp (c₀/4*δ)) :=
      hTcard.trans (mul_le_mul_of_nonneg_left (hsq δ hpos) (Nat.cast_nonneg N))
    have he : Real.exp (c₀/4*δ) * Real.exp (-c₀ * ((δ : ℝ)/2)) = Real.exp (-(c₀/4) * δ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (g.L+1 : ℝ)^2 * (2 * (κ * T.card * Real.exp (-c₀ * ((δ : ℝ)/2))))
        ≤ (g.L+1 : ℝ)^2 *
          (2 * (κ * (N * (K₁ * Real.exp (c₀/4*δ))) * Real.exp (-c₀ * ((δ : ℝ)/2)))) := by
          gcongr
      _ = _ := by rw [← he]; ring
  have hl : (δ : ℝ) ≤ 2*(l : ℝ) + 1 := by
    have : δ ≤ 2*l + 1 := by dsimp only [l]; omega
    exact_mod_cast this
  have hdecay : Real.exp (-v*l) ≤ Real.exp (v/2) * Real.exp (-(v/2) * δ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hr1 : Real.exp (-(v/2) * δ) ≤ Real.exp (-windowRate v c₀ * δ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))
  have hr2 : Real.exp (-(c₀/4) * δ) ≤ Real.exp (-windowRate v c₀ * δ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))) (Nat.cast_nonneg _))
  have hE1 : E * N * Real.exp (-v*l) ≤
      E * N * Real.exp (v/2) * Real.exp (-windowRate v c₀ * δ) := by
    rw [mul_assoc (E * N)]
    exact mul_le_mul_of_nonneg_left
      (hdecay.trans (mul_le_mul_of_nonneg_left hr1 (Real.exp_pos _).le)) (by positivity)
  have hV := h3.trans (hvar.trans (mul_le_mul_of_nonneg_left hr2 (by positivity)))
  have htri : abs ((∫ q, f q ∂p.kernel (B.erase y) a) - ∫ q, f q ∂p.kernel (B.erase y) a') ≤
      E * N * Real.exp (-v*l) + E * N * Real.exp (-v*l) +
      abs ((∫ q, H (free q) ∂p.kernel (B.erase y) a) -
        ∫ q, H (free q) ∂p.kernel (B.erase y) a') := by
    rw [abs_le]
    have e1 := abs_le.mp h1
    have e2 := abs_le.mp h2
    have e3 := abs_le.mp (le_refl (abs ((∫ q, H (free q) ∂p.kernel (B.erase y) a) -
      ∫ q, H (free q) ∂p.kernel (B.erase y) a')))
    constructor
    · linarith [e1.1, e2.2, e3.1]
    · linarith [e1.2, e2.1, e3.2]
  refine htri.trans ((add_le_add (add_le_add hE1 hE1) hV).trans ?_)
  have he0 := (Real.exp_pos (-windowRate v c₀ * δ)).le
  unfold windowFactor
  nlinarith

end Window

end SigmaModel.CalReverseMGF
