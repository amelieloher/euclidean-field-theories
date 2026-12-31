module

public import SigmaModel.Proofs.Point.Dyadic.Stage
public import SigmaModel.Proofs.Point.Dyadic.Telescope
public import SigmaModel.Proofs.Point.Dyadic.Numeric
public import SigmaModel.Proofs.Spin.Grouped.Level

/-! Conditional dual bounds for the full prediction telescope, L7644–L7654. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.PointDyadic

noncomputable section

/-- Scalar components of the microscopic prediction residual. -/
def predictionSource {n l R m : ℕ} (β B : ℝ)
    (P : pointMiddle (0 : Site 0 0) m → Config (square (0 : Site 0 0) m) n → Tensor n l)
    (c : pointMiddle (0 : Site 0 0) m → ℝ) (q : Config (Site R R) n) :
    EuclideanSpace ℂ (Fin l → Fin n) :=
  WithLp.toLp 2 fun a => ((∑ z, c z * ((spinAmplitude n l β B)⁻¹ *
    harmonic l (q (toTorus R z.1) : Amb n) a - P z (fun y => q (toTorus R y)) a)) : ℝ)

private theorem source_measurable {n l R m : ℕ} (hn : 2 ≤ n) (β B : ℝ)
    (P : pointMiddle (0 : Site 0 0) m → Config (square (0 : Site 0 0) m) n → Tensor n l)
    (hP : ∀ x, Measurable (P x)) (c : pointMiddle (0 : Site 0 0) m → ℝ) :
    Measurable (predictionSource (R := R) β B P c) := by
  unfold predictionSource
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro a
  apply Complex.continuous_ofReal.measurable.comp
  apply Finset.measurable_sum
  intro z _
  have hq : Measurable (fun q : Config (Site R R) n =>
      harmonic l (q (toTorus R z.1) : Amb n) a) :=
    (PiLp.continuous_apply 2 _ a).measurable.comp
      ((SpinGrouped.harmonic_continuous_sphere hn (l := l)).measurable.comp
        (measurable_pi_apply (toTorus R z.1)))
  have hrestrict : Measurable (fun q : Config (Site R R) n =>
      fun y : square (0 : Site 0 0) m => q (toTorus R y.1)) :=
    Measurable.of_eval fun y => measurable_pi_apply _
  have hq' := (PiLp.continuous_apply 2 _ a).measurable.comp ((hP z).comp hrestrict)
  exact (hq.const_mul _ |>.sub hq').const_mul (c z)

private theorem comparison_components {n l L j J : ℕ} {T : ℕ → ℕ} [∀ k, NeZero (T k)]
    {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ} {D : SpinPredictionData n l g b 0}
    {p : ℝ≥0} {M' A C Cr Cm K : ℝ}
    (H : Comparison (L := L) (j := j) (J := J) T g b B β D p M' A C Cr Cm)
    (hK : 6*C*Cm*Cr ≤ K) (hK' : 3*C ≤ K)
    {G : ℕ → Lattice → Lattice → ℝ} {d : ℕ}
    (ht : SpinPredictionTests G B j A d D) (hB₀ : B 0 = β)
    (hlarge : 2*A ≤ B j) (hanti : ∀ i ≤ j, B j ≤ B i)
    (hreturn : ∀ (i : Fin j) (s : ℝ), 0 < s →
      ReturnAt (n := n) (L := L) T g b B β p M' Cr s (i.isLt.trans H.hjJ))
    (P : pointMiddle (0 : Site 0 0) (L^J) → Config (square (0 : Site 0 0) (L^J)) n →
      Tensor n l)
    (_hP : ∀ x, Measurable (P x))
    (hPeq : ∀ q : Config (Site (T 0) (T 0)) n, ∀ x,
      P x (fun y => q (toTorus (T 0) y)) =
        pointPred (rectChain T T) D β (B j) j (Bg.centeredSite x.1) q) :
    ∀ (s : ℝ), 0 < s → ∀ c : pointMiddle (0 : Site 0 0) (L^J) → ℝ,
      let X := rectChain T T
      let _ν := X.locHistoryLaw (n := n) g b β J
      let μ := torusLaw β (T 0) (T 0) n
      let Q := square (0 : Site (T 0) (T 0)) (L^J)
      let N₁ := ∑ x, |c x|
      let N₂ := Real.sqrt (∑ x, (c x)^2)
      ∃ Fhat : (Fin l → Fin n) → Fin j × Bool → Config (X.Grp 0) n → ℝ,
        (∀ a k, Measurable (Fhat a k)) ∧ (∀ a k, MemLp (Fhat a k) 2 μ) ∧
        (∀ᵐ q ∂μ, ∀ a, (predictionSource β (B j) P c q) a =
          ∑ k, (Fhat a k q : ℂ)) ∧
        ∀ (a : Fin l → Fin n) (i : Fin j),
        (∑ k : Bool, eLpNorm (pointDual β s Q (scalarSource (Fhat a (i,k))))
          (p : ℝ≥0∞) μ) ≤
          ENNReal.ofReal (K*(B i/B j)^spinNu n l *
            ((L : ℝ)^(i:ℕ)/(s*(B i).sqrt)*min N₁ ((L : ℝ)^(i:ℕ)*N₂) +
              (B i)^(-M')*N₁)) +
          ENNReal.ofReal (K*(B i/B j)^spinNu n l * (b i)^(-M')*N₁) := by
  classical
  intro s hs c X ν μ Q N₁ N₂
  let I := Fin l → Fin n
  let x := fun z : pointMiddle (0 : Site 0 0) (L^J) => Bg.centeredSite z.1
  let W := fun i : Fin j => 3*(B i/B j)^spinNu n l
  let w := fun (i : Fin j) z => c z*(D.amplitude i (x z)/spinAmplitude n l β (B j))
  have hB := (H.strength j le_rfl).1
  have hW (i : Fin j) : 0 ≤ W i := by
    have hi := (H.strength i i.isLt.le).1
    dsimp [W]
    positivity
  have hw (i : Fin j) (z : pointMiddle (0 : Site 0 0) (L^J)) : |w i z| ≤ W i*|c z| := by
    have hh := weight_bound H.hn H.hβ hB₀ H.hA hB hlarge (hanti i i.isLt.le)
      i.isLt.le ht (x z)
    rw [show w i z = c z*(D.amplitude i (x z)/spinAmplitude n l β (B j)) from rfl,
      abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  have hcont (i : Fin j) (a : I) (z : pointMiddle (0 : Site 0 0) (L^J)) :
      Continuous (difference (X := X) D i (x z) a) :=
    difference_continuous D i (x z) a
      (ht i (by omega) _).2.2.2.1 (ht (i+1) (by omega) _).2.2.2.1
  have hstage (a : I) (i : Fin j) :=
    stage H i a s hs c (w i) (W i) (hW i) (hw i) (hcont i a) (hreturn i s hs)
  choose f e hf he hfL heL heq hfb heb using hstage
  let F (a : I) (k : Fin j × Bool) := if k.2 then e a k.1 else f a k.1
  have hFm (a : I) (k : Fin j × Bool) : Measurable (F a k) := by
    unfold F
    split
    · exact he _ _
    · exact hf _ _
  have hFL (a : I) (k : Fin j × Bool) : MemLp (F a k) 2 ν := by
    unfold F
    split
    · exact heL _ _
    · exact hfL _ _
  let : IsProbabilityMeasure ν := by
    obtain ⟨Ag,hreg⟩ := H.regular
    exact (LocHistoryMarginals.proof n H.hn g Ag b β J X H.compat hreg).1
  obtain ⟨Ag,hreg⟩ := H.regular
  let Fhat := fun (a : I) (k : Fin j × Bool) => X.liftHat g b (F a k)
  have hFhatm (a : I) (k : Fin j × Bool) : Measurable (Fhat a k) :=
    CostLabelOne.measurable_liftHat X g b Ag (by have := H.hn; omega) β hreg _ (hFm a k)
  have hzero : X.locMarginal (n := n) g b β 0 = μ :=
    LocReflectionProof.rectangular_marginal_zero T T g b β (by have := H.hn; omega)
  have hFhatL (a : I) (k : Fin j × Bool) : MemLp (Fhat a k) 2 μ := by
    have h := (Tools.liftHat_memLp X g b Ag (by have := H.hn; omega : 2 ≤ n) β hreg
      2 (by norm_num) (F a k) (by simpa using hFL a k)).1
    rw [hzero] at h
    simpa using h
  have hidentity (a : I) : ∀ᵐ q ∂μ, (predictionSource β (B j) P c q) a = ∑ k, (Fhat a k q : ℂ) := by
    have hh := averaged_telescope (X := X) H.hn H.compat hreg H.hjJ.le D ht x c a (F a)
      (fun k => (hFL a k).integrable (by norm_num)) (fun i h => by
        simpa [F,w] using heq a i h)
    rw [hzero] at hh
    filter_upwards [hh] with q hq
    unfold predictionSource
    change Complex.ofReal (∑ z, c z * ((spinAmplitude n l β (B j))⁻¹ *
      harmonic l (q (toTorus (T 0) z.1) : Amb n) a -
      P z (fun y => q (toTorus (T 0) y)) a)) = _
    rw [← Complex.ofReal_sum]
    congr 1
    rw [← hq]
    apply Finset.sum_congr rfl
    intro z _
    rw [hPeq q z]
    have hz : toTorus (T 0) z.1 = (X.per 0).proj (x z) := by
      simp [X,x,Periods.square,Bg.centeredSite,toTorus,coordInt,
        ZMod.valMinAbs_def_zero]
    rw [hz]
  have hbudget (a : I) (i : Fin j) :
      (∑ k : Bool, eLpNorm (pointDual β s Q (scalarSource (Fhat a (i,k))))
        (p : ℝ≥0∞) μ) ≤
      ENNReal.ofReal (K*(B i/B j)^spinNu n l *
        ((L : ℝ)^(i:ℕ)/(s*(B i).sqrt)*min N₁ ((L : ℝ)^(i:ℕ)*N₂) +
          (B i)^(-M')*N₁)) +
      ENNReal.ofReal (K*(B i/B j)^spinNu n l * (b i)^(-M')*N₁) := by
    simp only [Fintype.sum_bool, Fhat, F, Bool.false_eq_true, ite_eq_right, ite_eq_left,
      not_false_eq_true]
    rw [add_comm]
    apply add_le_add
    · apply (hfb a i).trans
      apply ENNReal.ofReal_le_ofReal
      dsimp [W]
      have hnon : 0 ≤ (B i/B j)^spinNu n l := by
        have hi := (H.strength i i.isLt.le).1
        positivity
      have hpos : 0 ≤ (L : ℝ)^(i:ℕ)/(s*(B i).sqrt)*min N₁ ((L : ℝ)^(i:ℕ)*N₂) +
          (B i)^(-M')*N₁ := by
        have hi := (H.strength i i.isLt.le).1
        dsimp [N₁,N₂]
        positivity
      calc
        _ = (6*C*Cm*Cr)*(B i/B j)^spinNu n l * _ := by dsimp [N₁,N₂]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hnon) hpos
    · apply (heb a i).trans
      apply ENNReal.ofReal_le_ofReal
      dsimp [W]
      have hi := (H.strength i i.isLt.le).1
      have hb := (H.strength i i.isLt.le).2.1
      calc
        _ = (3*C)*(B i/B j)^spinNu n l * (b i)^(-M')*N₁ := by dsimp [N₁]; ring
        _ ≤ _ := by
          gcongr
  exact ⟨Fhat,hFhatm,hFhatL,ae_all_iff.2 hidentity,hbudget⟩

theorem comparison_bound {n l L j J : ℕ} {T : ℕ → ℕ} [∀ k, NeZero (T k)]
    {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ} {D : SpinPredictionData n l g b 0}
    {p : ℝ≥0} {M M' A C Cr Cm K Cfinal : ℝ}
    (H : Comparison (L := L) (j := j) (J := J) T g b B β D p M' A C Cr Cm)
    (hK : 6*C*Cm*Cr ≤ K) (hK' : 3*C ≤ K)
    {G : ℕ → Lattice → Lattice → ℝ} {d : ℕ}
    (ht : SpinPredictionTests G B j A d D) (hB₀ : B 0 = β)
    (hlarge : 2*A ≤ B j) (hanti : ∀ i ≤ j, B j ≤ B i)
    (hreturn : ∀ (i : Fin j) (s : ℝ), 0 < s →
      ReturnAt (n := n) (L := L) T g b B β p M' Cr s (i.isLt.trans H.hjJ))
    (hsum : ∀ N₁ N₂ s : ℝ, 0 ≤ N₁ → 0 ≤ N₂ → 0 < s →
      (∑ _ : Fin l → Fin n, ∑ i : Fin j, (ENNReal.ofReal (K*(B i/B j)^spinNu n l *
        ((L : ℝ)^(i:ℕ)/(s*(B i).sqrt)*min N₁ ((L : ℝ)^(i:ℕ)*N₂) +
          (B i)^(-M')*N₁)) +
        ENNReal.ofReal (K*(B i/B j)^spinNu n l * (b i)^(-M')*N₁))) ≤
        ENNReal.ofReal (Cfinal*((L : ℝ)^j/(s*(B j).sqrt)*min N₁ ((L : ℝ)^j*N₂) +
          (B j)^(-M)*N₁)))
    (P : pointMiddle (0 : Site 0 0) (L^J) → Config (square (0 : Site 0 0) (L^J)) n →
      Tensor n l)
    (hP : ∀ x, Measurable (P x))
    (hPeq : ∀ q : Config (Site (T 0) (T 0)) n, ∀ x,
      P x (fun y => q (toTorus (T 0) y)) =
        pointPred (rectChain T T) D β (B j) j (Bg.centeredSite x.1) q) :
    PointPredictionBound β (B j) (p : ℝ) M Cfinal (L^j) (L^J)
      (0 : Site (T 0) (T 0)) (torusLaw β (T 0) (T 0) n) P := by
  classical
  intro s hs c V N₁ N₂
  let X := rectChain T T
  let μ := torusLaw β (T 0) (T 0) n
  let Q := square (0 : Site (T 0) (T 0)) (L^J)
  have hV : V = predictionSource (R := T 0) β (B j) P c := by
    funext q
    ext a
    simp [V,predictionSource,zero_add]
  rw [hV]
  obtain ⟨Fhat,hm,hL,hid,hbudget⟩ :=
    comparison_components H hK hK' ht hB₀ hlarge hanti hreturn P hP hPeq s hs c
  have hinv := (Bg.TorusDisintegration.proof n (by have := H.hn; omega) β (T 0) (T 0)).2 Q
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p from one_le_two.trans H.hmoment)
  have hp' : ENNReal.ofReal (p : ℝ) = (p : ℝ≥0∞) := by simp
  rw [hp']
  have hdual := dual_sum (by have := H.hn; omega : 0 < n) H.hβ hs Q hinv p hp
    (predictionSource β (B j) P c)
    (source_measurable (by have := H.hn; omega) β (B j) P hP c) Fhat hm hL hid
  rw [hp'] at hdual
  refine hdual.trans ?_
  simp_rw [Fintype.sum_prod_type]
  exact (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hbudget a i).trans
    (by simpa only [Nat.cast_pow] using
      hsum N₁ N₂ s (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _) hs)

end

end SigmaModel.PointDyadic



