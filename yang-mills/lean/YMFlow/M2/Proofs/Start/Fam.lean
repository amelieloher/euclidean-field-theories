module

public import YMFlow.M2.Proofs.Start.Chain
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.OneStep.OneStep01

/-!
# l.start: families of terms `κ_i g_i(exp(sA))`

A term `A ↦ κ g(exp(sA))` with `g` a function of the links of a finite set `Y`: its derivatives vanish at
links outside `Y`, and by the chain rule (`Chain`) its derivative of order `j` in directions of size at most
`r` is at most `|κ| j! (Cm j r s)^j Σ_{1≤l≤j} ‖D^lg‖_∞`. For a family of such terms, the weighted sum of
(e.norm) at a link `e₁` is at most the sum over the terms whose support contains `e₁` of the bound of the
term times `(1 + diam Y_i)^D |Y_i|^j`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow Filter Topology
open scoped ENNReal NNReal

variable {N : ℕ}

/-- A function of the links of `X` has derivative `0` at a tuple of links one of which is not in `X`. -/
theorem dirDeriv_eq_zero_of_dep {G : Field ℤ (Lie N) → ℝ} {X : Set (Link ℤ)} (hG : DependsOn G X)
    {j : ℕ} (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) (i : Fin j)
    (hi : es i ∉ X) : dirDeriv G A es Xs = 0 := by
  unfold dirDeriv
  refine YMFlow.Lib.Taylor.iteratedFDeriv_eq_zero_of_invariant_Localisation
    (v := (Pi.single i 1 : Fin j → ℝ)) ?_ j 0 _ i rfl
  intro t r
  rw [YMFlow.Lib.Taylor.slice_add_single]
  apply hG
  intro f hf
  have hne : f ≠ es i := fun h => hi (h ▸ hf)
  simp [atLink, Pi.single_apply, hne]

/-- The term `A ↦ κ g(exp(sA))` depends on the links of `Y` if `g` does. -/
theorem dependsOn_expTerm (κ : ℝ) {g : Field ℤ (SU N) → ℝ} {Y : Set (Link ℤ)} (hg : DependsOn g Y)
    (s : ℝ) : DependsOn (fun A : Field ℤ (Lie N) => κ * g (expField (s • A))) Y := by
  intro A A' h
  simp only
  congr 1
  apply hg
  intro e he
  simp [expField, h e he]

/-- `IsCk 6` gives the smoothness of the chart needed by the chain rule, at every order `j ≤ 6`. -/
theorem chart_contDiffAt_of_isCk {g : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)} (hg : IsCk 6 g Y)
    {j : ℕ} (hj : j ≤ 6) (U : Field ℤ (SU N)) : ContDiffAt ℝ j (chart g Y U) 0 :=
  (hg U).of_le (by exact_mod_cast hj)

/-- **The bound of one term**: `|D^j(κ g(exp(sA)))| ≤ |κ| j! (Cm j r s)^j Σ_{1≤l≤j} ‖D^lg‖_∞`. -/
theorem enorm_dirDeriv_expTerm_le (κ : ℝ) (g : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (hY : DependsOn g (Y : Set (Link ℤ))) (hg : IsCk 6 g Y) {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6)
    {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ j → ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      ContDiffAt ℝ i (YMFlow.Lib.Misc.logExp s A) 0 ∧
        ‖iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ)
    (Xs : Fin j → Lie N) {r : ℝ} (hr : 0 ≤ r) (hXs : ∀ i, ‖Xs i‖ ≤ r) :
    ‖dirDeriv (fun A : Field ℤ (Lie N) => κ * g (expField (s • A))) A es Xs‖ₑ ≤
      ENNReal.ofReal (|κ| * j.factorial * (Cm * (j * r) * s) ^ j) *
        ∑ l ∈ Finset.Icc 1 j, supDeriv g Y l := by
  obtain ⟨hc, hb⟩ := expSlice_bound g Y hY hj1 hCm1 hCm hs0 hs1 A
    (chart_contDiffAt_of_isCk hg hj6 _) es Xs hr hXs
  have e1 : dirDeriv (fun A : Field ℤ (Lie N) => κ * g (expField (s • A))) A es Xs =
      κ * iteratedFDeriv ℝ j (expSlice g s A es Xs) 0 (fun i => Pi.single i 1) := by
    unfold dirDeriv
    have : (fun t : Fin j → ℝ => (fun A : Field ℤ (Lie N) => κ * g (expField (s • A)))
        (A + ∑ i, t i • atLink (es i) (Xs i))) = fun t => κ • expSlice g s A es Xs t := rfl
    rw [this, iteratedFDeriv_const_smul_apply' hc]
    rfl
  have hv : ‖iteratedFDeriv ℝ j (expSlice g s A es Xs) 0 (fun i => Pi.single i 1)‖ ≤
      ‖iteratedFDeriv ℝ j (expSlice g s A es Xs) 0‖ := by
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have : ∏ i : Fin j, ‖(Pi.single i 1 : Fin j → ℝ)‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
          by_cases h : k = i <;> simp [h]
    calc _ ≤ ‖iteratedFDeriv ℝ j (expSlice g s A es Xs) 0‖ * 1 := by gcongr
      _ = _ := mul_one _
  have hsum : ENNReal.ofReal (∑ l ∈ Finset.Icc 1 j, ‖derivX g Y (expField (s • A)) l‖) ≤
      ∑ l ∈ Finset.Icc 1 j, supDeriv g Y l := by
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun l => ‖derivX g Y (expField (s • A)) l‖)
      (fun _ _ => by positivity)]
    refine Finset.sum_le_sum fun l _ => ?_
    refine le_trans (le_of_eq ?_) (YMFlow.Lib.OneStep.le_supDeriv g Y (expField (s • A)) l)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  have hpos : 0 ≤ |κ| * j.factorial * (Cm * (j * r) * s) ^ j := by positivity
  rw [e1, ← ofReal_norm, norm_mul, Real.norm_eq_abs]
  calc ENNReal.ofReal (|κ| * ‖iteratedFDeriv ℝ j (expSlice g s A es Xs) 0 fun i => Pi.single i 1‖)
      ≤ ENNReal.ofReal (|κ| * j.factorial * (Cm * (j * r) * s) ^ j *
          ∑ l ∈ Finset.Icc 1 j, ‖derivX g Y (expField (s • A)) l‖) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc |κ| * ‖iteratedFDeriv ℝ j (expSlice g s A es Xs) 0 fun i => Pi.single i 1‖
            ≤ |κ| * (j.factorial * (∑ i ∈ Finset.Icc 1 j, ‖derivX g Y (expField (s • A)) i‖) *
                (Cm * (j * r) * s) ^ j) := by gcongr; exact hv.trans hb
          _ = _ := by ring
    _ = ENNReal.ofReal (|κ| * j.factorial * (Cm * (j * r) * s) ^ j) *
          ENNReal.ofReal (∑ l ∈ Finset.Icc 1 j, ‖derivX g Y (expField (s • A)) l‖) :=
        ENNReal.ofReal_mul hpos
    _ ≤ _ := by gcongr

/-- The diameter of a tuple of links of `Y` is at most the diameter of `Y`. -/
theorem tupleDiam_le_sdiam {l : ℕ} {Y : Finset (Link ℤ)} {es : Fin l → Link ℤ}
    (h : ∀ i, es i ∈ Y) : tupleDiam es ≤ sdiam Y := by
  unfold tupleDiam sdiam
  refine Finset.sup_le fun st _ => ?_
  exact Finset.le_sup (f := fun ee : Link ℤ × Link ℤ => ldist ee.1 ee.2) (b := (es st.1, es st.2))
    (Finset.mem_product.2 ⟨h st.1, h st.2⟩)

/-- **The weighted sum of a family** at the link `e₁`: if the contribution `b i es` of the term `i` is at
most `B i` and vanishes unless the links are in `Y i`, the weighted sum over the tuples is at most the sum
over the terms with `e₁ ∈ Y i` of `B i (1 + diam Y_i)^D |Y_i|^j`. -/
theorem famSum_le {ι : Type} (Y : ι → Finset (Link ℤ)) {j : ℕ}
    (b : ι → (Fin (j + 1) → Link ℤ) → ℝ≥0∞) (B : ι → ℝ≥0∞) (hb : ∀ i es, b i es ≤ B i)
    (hz : ∀ i es, (∃ l, es l ∉ Y i) → b i es = 0) {D : ℝ} (hD : 0 ≤ D) (e₁ : Link ℤ) :
    ∑' es : Fin j → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
          ∑' i, b i (Fin.cons e₁ es) ≤
      ∑' i, if e₁ ∈ Y i then
        B i * ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) * ((Y i).card : ℝ≥0∞) ^ j else 0 := by
  classical
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun i => ?_
  split_ifs with he
  · set S : Finset (Fin j → Link ℤ) := Fintype.piFinset fun _ => Y i
    have hout : ∀ es ∉ S, ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
        b i (Fin.cons e₁ es) = 0 := by
      intro es hes
      have : ∃ l, (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) l ∉ Y i := by
        simp only [S, Fintype.mem_piFinset, not_forall] at hes
        obtain ⟨l, hl⟩ := hes
        exact ⟨l.succ, by simpa using hl⟩
      rw [hz i _ this, mul_zero]
    rw [tsum_eq_sum (s := S) hout]
    have hcard : (S.card : ℝ≥0∞) = ((Y i).card : ℝ≥0∞) ^ j := by
      simp [S, Fintype.card_piFinset]
    calc ∑ es ∈ S, ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
          b i (Fin.cons e₁ es)
        ≤ ∑ _es ∈ S, ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) * B i := by
          refine Finset.sum_le_sum fun es hes => ?_
          have hall : ∀ l, (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) l ∈ Y i := by
            intro l
            refine Fin.cases ?_ (fun l => ?_) l
            · simpa using he
            · simp only [S, Fintype.mem_piFinset] at hes
              simpa using hes l
          gcongr
          · exact_mod_cast tupleDiam_le_sdiam hall
          · exact hb i _
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
  · have : ∀ es : Fin j → Link ℤ, b i (Fin.cons e₁ es) = 0 := fun es =>
      hz i _ ⟨0, by simpa using he⟩
    simp [this]

end YMFlow.M2.Proofs.Start
