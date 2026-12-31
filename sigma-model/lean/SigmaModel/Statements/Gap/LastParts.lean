module

public import SigmaModel.Statements.Gap.Last
public import SigmaModel.Statements.Del.Removal
public import SigmaModel.Statements.Del.Final
public import SigmaModel.Statements.Grad.Assembly

/-!
# p.gap.last in parts, P2:L6170–6230
One pair of spin fields for each vertex carries the resampling estimate to the terminal law.
At three components the pair is joined by a common history, at four or more by a path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Gap Compact Hist Grad Stiff Del

/-- The four faces at a vertex, P2:L6187, L6227–6229. -/
def GapVertexGeometry.Stmt : Prop :=
  ∀ K R : ℕ, 2 ≤ K → 3 ≤ R/K → ∀ [NeZero R] [NeZero (R/K)],
    Function.Injective (Cal.spinSite R K) ∧
    (∀ z, incidentInterior (R := R) (K := K) z ⊆
      Compact.neighbourhood {Cal.spinSite R K z} (10*K)) ∧
    (∀ z, (incidentBonds (R := R) (K := K) z).card ≤ 100*K^2) ∧
    ∀ x : Site R R,
      (Finset.univ.filter fun z => x ∈ incidentInterior (R := R) (K := K) z).card ≤ 4

/-- A changed vertex moves the output only in the interior of its four faces, since the outer
sides use unchanged data. P2:L6187. -/
def GapOutputInterior.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K R : ℕ, 2 ≤ K → 3 ≤ R/K →
    ∀ [NeZero R] [NeZero (R/K)], ∀ (a₂ : ℝ) (cut : PassProfile 1 2),
    8 ≤ a₂ → ∀ (cK : ℝ), 0 < cK → ∀ S : Cal.Samplers n, S.PiecesValid K a₂ cut cK →
    ∀ (z : Site (R/K) (R/K)) (p p' : Cal.Vertices R K n), (∀ y ≠ z, p y = p' y) →
      ∀ x ∉ incidentInterior (R := R) (K := K) z, Cal.output S p x = Cal.output S p' x

/-- Two conditional draws at one vertex, read as spin fields. Both have the terminal law.
P2:L6184–6187. -/
def GapResamplePair.Stmt : Prop :=
  ∀ n L : ℕ, ∀ r : Del.Rules n L, r.Valid → ∀ a₃ ≥ 3*r.a₂,
  ∀ cK : ℝ, 0 < cK → ∀ S : Cal.Samplers n, S.PiecesValid r.t.mesh r.a₂ r.cut cK →
  ∀ a : ℝ, 0 < a →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
  ∀ β ≥ β₀, ∀ R : ℕ, a*rBeta n β ≤ R → ∀ hs : (r.schedule H β R).Valid,
  ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    TerminalMargin (r.schedule H β R) hs r.t a₃ r.s₀ →
    let s := r.schedule H β R
    let i := Fin.last s.J
    ∀ [hne : NeZero (s.sideAt false s.J/r.t.mesh)],
    letI : NeZero (s.sideAt false i/r.t.mesh) := hne
    ∀ hm : Measurable (Cal.energy (K := r.t.mesh) S (terminalW D r.t false)
      r.a₂ r.cut),
    ∀ C₀ > (0 : ℝ), (terminalVertex D r.t false S r.a₂ r.cut hm).resamples C₀ →
    let ν := finalLaw D r.t r.a₂ r.cut
    ∃ pair : Site (s.sideAt false i/r.t.mesh) (s.sideAt false i/r.t.mesh) →
        Measure (Config (s.LevelSite false i) n × Config (s.LevelSite false i) n),
      (∀ z, (pair z).map Prod.fst = ν ∅ ∧ (pair z).map Prod.snd = ν ∅ ∧
        ∀ᵐ w ∂pair z, Cal.outputAdmissible (K := r.t.mesh) r.a₂ w.1 ∧
          Cal.outputAdmissible (K := r.t.mesh) r.a₂ w.2 ∧
          agreesOff (incidentInterior (R := s.sideAt false i) (K := r.t.mesh) z) w.1 w.2) ∧
      ∀ g : Config (s.LevelSite false i) n → ℂ, Measurable g → (∃ B, ∀ q, ‖g q‖ ≤ B) →
        ENNReal.ofReal (varL2 (ν ∅) g) ≤ ENNReal.ofReal C₀*∑ z, pairCost g (pair z)

/-- The projected test and its history mean are bounded, measurable and smooth on the chart.
P2:L6180, L3499–3503. -/
def GapFinalSmooth.Stmt : Prop :=
  ∀ n L : ℕ, ∀ r : Del.Rules n L, r.Valid →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ β R, ∀ hs : (r.schedule H β R).Valid,
  ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
  ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
  letI := (r.schedule H β R).levelNeZero hs false 0
  ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
    Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    let i := Fin.last (r.schedule H β R).J
    letI := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
    let F := projected K f i
    let g := finalMean D K f
    boundedTest f ∧ Measurable F ∧ Measurable g ∧ (∃ B, ∀ q, ‖F q‖ ≤ B) ∧ (∃ B, ∀ q, ‖g q‖ ≤ B) ∧
      ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart r.t.τ)) ∧
      ContDiffOn ℝ ∞ (normalizedExtension g) (ambientChart (chart r.t.τ))

/-- Two fields which agree off a disk, joined by a common history. P2:L6189–6197. -/
def GapThreePair.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Del.Rules 3 L, r.Valid →
  ∀ b₁ : ℕ, 10*r.t.mesh < b₁ →
  ∃ uMax : ℝ, 0 < uMax ∧ uMax ≤ r.α/32 ∧ ∀ u : ℝ, 0 < u → u ≤ uMax →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ C : ℝ, 0 < C ∧
  ∀ β R, ∀ hs : (r.schedule H β R).Valid,
  ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
  ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
  letI := (r.schedule H β R).levelNeZero hs false 0
  ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
    Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    let s := r.schedule H β R
    let i := Fin.last s.J
    letI := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
    letI := (D.terminal false).order
    let ν := finalLaw D r.t r.a₂ r.cut
    ∀ (o : s.LevelSite false i)
      (pair : Measure (Config (s.LevelSite false i) 3 × Config (s.LevelSite false i) 3)),
      pair.map Prod.fst = ν ∅ → pair.map Prod.snd = ν ∅ →
      (∀ᵐ w ∂pair, agreesOff (Compact.neighbourhood {o} (10*r.t.mesh)) w.1 w.2) →
      pairCost (finalMean D K f) pair ≤ ENNReal.ofReal C*
        ((∫⁻ q, ENNReal.ofReal
          (finalRemovalAt (D.terminal false).data (projected K f i) u o q) ∂ν ∅) +
          diskCostAt (levelOmission (D.laws false) r.t D.b i) (projected K f i) b₁ o)

/-- The removal costs without omission are part of the total removal cost. -/
theorem gapRemoval_split {R n : ℕ} [NeZero R] {I : Type} [Fintype I] [LinearOrder I]
    (d : NoNoise R n I) (f : Spins R n → ℂ) (u : ℝ) (ν : Finset (Bond R) → Measure (Spins R n)) :
    ENNReal.ofReal (∫ q, historyRemoval d 1 none f (spinState q) ∂ν ∅) +
      ∑ o, ∫⁻ q, ENNReal.ofReal (finalRemovalAt d f u o q) ∂ν ∅ ≤ finalRemoval d f u ν 0 := by
  refine add_le_add ?_ (Finset.sum_le_sum fun o _ => ?_)
  · by_cases h : Integrable (fun q => historyRemoval d 1 none f (spinState q)) (ν ∅)
    · rw [ofReal_integral_eq_lintegral_ofReal h
        (Filter.Eventually.of_forall fun q => gradHistoryRemoval_nonneg _ _ _ _ _)]
      exact le_rfl
    · rw [integral_undef h,ENNReal.ofReal_zero]; exact zero_le
  · exact le_iSup₂_of_le ∅ (by simp) le_rfl

/-- The history variance, the resampling cost and the removal cost together. -/
theorem gapLast_scalar {V W I C₀ C₂ C₃ : ℝ} (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {S A T Q : ℝ≥0∞} (h1 : V-W ≤ 2*I) (h2 : ENNReal.ofReal W ≤ ENNReal.ofReal C₀*S)
    (h3 : S ≤ ENNReal.ofReal C₃*(A+Q)) (h4 : ENNReal.ofReal I+A ≤ T)
    (h5 : T ≤ ENNReal.ofReal C₂*Q) :
    ENNReal.ofReal V ≤ ENNReal.ofReal (C₀*C₃*(C₂+1)+2*C₂)*Q := by
  have e1 : ENNReal.ofReal V ≤ ENNReal.ofReal W+2*ENNReal.ofReal I := by
    refine (ENNReal.ofReal_le_ofReal (show V ≤ W+2*I by linarith)).trans
      (ENNReal.ofReal_add_le.trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  have hA : A ≤ ENNReal.ofReal C₂*Q := (le_add_self.trans h4).trans h5
  have hI : ENNReal.ofReal I ≤ ENNReal.ofReal C₂*Q := (le_self_add.trans h4).trans h5
  calc ENNReal.ofReal V ≤ ENNReal.ofReal W+2*ENNReal.ofReal I := e1
    _ ≤ ENNReal.ofReal C₀*(ENNReal.ofReal C₃*(ENNReal.ofReal C₂*Q+Q))+
        2*(ENNReal.ofReal C₂*Q) := by
      refine add_le_add (h2.trans (mul_le_mul_right (h3.trans ?_) _)) (mul_le_mul_right hI _)
      exact mul_le_mul_right (add_le_add hA le_rfl) _
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hC₀,ENNReal.ofReal_add hC₂ zero_le_one,ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
      ring

/-- p.gap.last at three components, P2:L6189–6197. -/
theorem assembleGapLastThree (var : GapFinalVariance.Stmt) (removal : DelTerminalRemoval.Stmt)
    (pair : GapResamplePair.Stmt) (three : GapThreePair.Stmt) (geom : GapVertexGeometry.Stmt)
    (smooth : GapFinalSmooth.Stmt) : GapLastThree.Stmt := by
  intro L r hr b₁ hb₁ hb₁'
  obtain ⟨uMax,hu0,huα,three⟩ := three L r hr b₁ hb₁
  refine ⟨uMax,hu0,huα,?_⟩
  intro u hu hu' a₃ ha₃ cK hcK S hS a ha
  obtain ⟨H₁,hH₁,var⟩ := var 3 L r hr
  obtain ⟨C₂,H₂,P,hC₂,hH₂,removal⟩ := removal 3 L r hr b₁ hb₁ hb₁' u hu (hu'.trans huα) a ha
  obtain ⟨H₃,hH₃,pair⟩ := pair 3 L r hr a₃ ha₃ cK hcK S hS a ha
  obtain ⟨H₄,hH₄,three⟩ := three u hu hu'
  obtain ⟨H₅,hH₅,smooth⟩ := smooth 3 L r hr
  refine ⟨max H₁ (max H₂ (max H₃ (max H₄ H₅))),hH₁.trans (le_max_left _ _),?_⟩
  intro H hH C₀ hC₀
  obtain ⟨h1,h2,h3,h4,h5⟩ : H₁ ≤ H ∧ H₂ ≤ H ∧ H₃ ≤ H ∧ H₄ ≤ H ∧ H₅ ≤ H := by
    simpa only [ge_iff_le,max_le_iff] using hH
  obtain ⟨β₂,hβ₂,removal⟩ := removal 0 H h2
  obtain ⟨β₃,hβ₃,pair⟩ := pair H h3
  obtain ⟨C₃,hC₃,three⟩ := three H h4
  refine ⟨C₀*C₃*(C₂+1)+2*C₂,max β₂ β₃,by positivity,hβ₂.trans (le_max_left _ _),?_⟩
  intro β hβ R hR hs D hD hmar s hne hm hres K hK f hf hf'
  have hb2 : β₂ ≤ β := (le_max_left _ _).trans hβ
  have hb3 : β₃ ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨hf1,sF,sg,-,hgB,-,-⟩ := smooth H h5 β R hs D hD K hK f hf hf'
  obtain ⟨-,v2⟩ := var H h1 β R hs D hD K hK f hf hf1
  obtain ⟨pr,p1,p2⟩ := pair β hb3 R hR hs D hD hmar hm C₀ hC₀ hres
  have p2 := p2 _ sg hgB
  have hrem := (removal β R hb2 hR hs D hD K hK f hf hf').2 rfl
  let i1 : NeZero (s.sideAt false (Fin.last s.J)) := s.levelNeZero hs false (Fin.last s.J)
  let i2 : NeZero (s.sideAt false (Fin.last s.J)/r.t.mesh) := hne
  let := (D.terminal false).order
  let i := Fin.last s.J
  let ν := finalLaw D r.t r.a₂ r.cut
  let A : Site (s.sideAt false i) (s.sideAt false i) → ℝ≥0∞ := fun o =>
    ∫⁻ q, ENNReal.ofReal (finalRemovalAt (D.terminal false).data (projected K f i) u o q) ∂ν ∅
  let B : Site (s.sideAt false i) (s.sideAt false i) → ℝ≥0∞ := fun o =>
    diskCostAt (levelOmission (D.laws false) r.t D.b i) (projected K f i) b₁ o
  have hQ : Qcost D r.t b₁ K f i = ∑ o, B o := rfl
  obtain ⟨g1,g2,-,-⟩ := geom r.t.mesh (s.sideAt false i) hmar.1 (by
    have h := (hmar.2 false).1
    have h' : 3*r.t.mesh ≤ s.sideAt false i := by
      change _ < s.sideAt false i at h; omega
    have h0 := hmar.1
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h')
  have step : ∑ z, pairCost (finalMean D K f) (pr z) ≤
      ENNReal.ofReal C₃*(∑ o, A o+∑ o, B o) := by
    have e1 : ∀ z, pairCost (finalMean D K f) (pr z) ≤
        ENNReal.ofReal C₃*(A (Cal.spinSite _ r.t.mesh z)+B (Cal.spinSite _ r.t.mesh z)) := by
      intro z
      obtain ⟨m1,m2,m3⟩ := p1 z
      refine three β R hs D hD K hK f hf hf' _ (pr z) m1 m2 (m3.mono fun w hw x hx => ?_)
      exact hw.2.2 x fun hx' => hx (g2 z hx')
    refine (Finset.sum_le_sum fun z _ => e1 z).trans ?_
    rw [← Finset.mul_sum,← Finset.sum_add_distrib]
    refine mul_le_mul_right ?_ _
    rw [← Finset.sum_image (f := fun o => A o+B o) fun x _ y _ h => g1 h]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hrem' : finalRemoval (D.terminal false).data (projected K f i) u ν 0 ≤
      ENNReal.ofReal C₂*∑ o, B o := by
    rw [pow_zero,mul_one] at hrem; exact hrem
  exact gapLast_scalar hC₀.le hC₂.le hC₃.le v2 p2 step
    (gapRemoval_split (D.terminal false).data (projected K f i) u ν) hrem'

/-- p.gap.last at four or more components, P2:L6199–6229. -/
theorem assembleGapLastHigher (var : GapFinalVariance.Stmt) (removal : DelTerminalRemoval.Stmt)
    (pair : GapResamplePair.Stmt) (grad : GapFinalGradient.Stmt)
    (path : GapTerminalPathEstimate.Stmt) (geom : GapVertexGeometry.Stmt)
    (smooth : GapFinalSmooth.Stmt) : GapLastHigher.Stmt := by
  intro n hn a₂ ha₂
  obtain ⟨a₃,K₀,ha₃,hK₀,path⟩ := path n hn a₂ ha₂
  refine ⟨a₃,K₀,ha₃,hK₀,?_⟩
  intro L r hr hra hmesh u hu huα cK hcK S hS a ha
  have ha₃' : a₃ ≥ 3*r.a₂ := by rw [hra]; exact ha₃
  let b₁ := max (10*r.t.mesh+1) r.moveRadius
  obtain ⟨H₁,hH₁,var⟩ := var n L r hr
  obtain ⟨C₂,H₂,P,hC₂,hH₂,removal⟩ := removal n L r hr b₁
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) (le_max_right _ _) u hu huα a ha
  obtain ⟨H₃,hH₃,pair⟩ := pair n L r hr a₃ ha₃' cK hcK S hS a ha
  obtain ⟨H₄,hH₄,path⟩ := path L r hr hra hmesh a ha
  obtain ⟨H₅,hH₅,smooth⟩ := smooth n L r hr
  obtain ⟨H₆,hH₆,grad⟩ := grad n L hn r hr u hu huα a₃ ha₃' a ha
  refine ⟨max H₁ (max H₂ (max H₃ (max H₄ (max H₅ H₆)))),hH₁.trans (le_max_left _ _),?_⟩
  intro H hH C₀ hC₀
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ : H₁ ≤ H ∧ H₂ ≤ H ∧ H₃ ≤ H ∧ H₄ ≤ H ∧ H₅ ≤ H ∧ H₆ ≤ H := by
    simpa only [ge_iff_le,max_le_iff] using hH
  obtain ⟨β₂,hβ₂,removal⟩ := removal 0 H h2
  obtain ⟨β₃,hβ₃,pair⟩ := pair H h3
  obtain ⟨C₃,β₄,hC₃,hβ₄,path⟩ := path H h4
  let m := 100*r.t.mesh^2
  obtain ⟨C₄,β₅,hC₄,hβ₅,grad⟩ := grad H h6 m
  refine ⟨C₀*(C₃*(4*C₄))*(C₂+1)+2*C₂,max (max β₂ β₃) (max β₄ β₅),by positivity,
    hβ₂.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro β hβ R hR hs D hD hmar s hne hm hres K hK f hf hf'
  obtain ⟨⟨hb2,hb3⟩,hb4,hb5⟩ : (β₂ ≤ β ∧ β₃ ≤ β) ∧ β₄ ≤ β ∧ β₅ ≤ β := by
    simpa only [ge_iff_le,max_le_iff] using hβ
  obtain ⟨hf1,sF,sg,-,hgB,-,hgs⟩ := smooth H h5 β R hs D hD K hK f hf hf'
  obtain ⟨-,v2⟩ := var H h1 β R hs D hD K hK f hf hf1
  obtain ⟨pr,p1,p2⟩ := pair β hb3 R hR hs D hD hmar hm C₀ hC₀ hres
  have p2 := p2 _ sg hgB
  have hrem := (removal β R hb2 hR hs D hD K hK f hf hf').1 hn
  have hgrad := grad β hb5 R hR hs D hD hmar K hK f hf hf'
  let i1 : NeZero (s.sideAt false (Fin.last s.J)) := s.levelNeZero hs false (Fin.last s.J)
  let i2 : NeZero (s.sideAt false (Fin.last s.J)/r.t.mesh) := hne
  let := (D.terminal false).order
  let i := Fin.last s.J
  let ν := finalLaw D r.t r.a₂ r.cut
  let g := finalMean D K f
  let P₀ := Pcost D r.φ r.t r.Kvel K f i
  have hP₀ : 0 ≤ P₀ := gradCost_nonneg _ _ _ _ _ _
  have hb : 1 ≤ D.b s.J := (hH₁.trans h1).trans (hD.2.2.2.1.2.2.1 s.J le_rfl)
  obtain ⟨-,-,g3,g4⟩ := geom r.t.mesh (s.sideAt false i) hmar.1 (by
    have h := (hmar.2 false).1
    have h' : 3*r.t.mesh ≤ s.sideAt false i := by
      change _ < s.sideAt false i at h; omega
    have h0 := hmar.1
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h')
  let G : Site (s.sideAt false i) (s.sideAt false i) → ℝ≥0∞ := fun x =>
    ⨆ (B : Finset (Bond (s.sideAt false i))) (_ : B.card ≤ m),
      ∫⁻ q, ENNReal.ofReal (complexSiteSq g q x) ∂ν B
  have hG : ∑ x, G x ≤ ENNReal.ofReal (C₄*P₀) := hgrad
  have step : ∑ z, pairCost g (pr z) ≤ ENNReal.ofReal (C₃*(4*C₄))*(0+ENNReal.ofReal P₀) := by
    have e1 : ∀ z, pairCost g (pr z) ≤ ENNReal.ofReal C₃*
        ∑ x ∈ incidentInterior (R := s.sideAt false i) (K := r.t.mesh) z, G x := by
      intro z
      obtain ⟨m1,m2,m3⟩ := p1 z
      refine (path β hb4 R hR hs D hD hmar z (pr z) m1 m2 m3 g sg
        (hgs.mono ?_)).trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => ?_) _)
      · rintro v ⟨h0,h1⟩; exact ⟨h0,h1.1⟩
      · exact le_iSup₂_of_le (incidentBonds z) (g3 z) le_rfl
    refine (Finset.sum_le_sum fun z _ => e1 z).trans ?_
    rw [← Finset.mul_sum,Finset.sum_comm' (t' := Finset.univ)
      (s' := fun x => Finset.univ.filter fun z =>
        x ∈ incidentInterior (R := s.sideAt false i) (K := r.t.mesh) z) (by simp)]
    have e2 : ∀ x, ∑ _z ∈ Finset.univ.filter (fun z =>
        x ∈ incidentInterior (R := s.sideAt false i) (K := r.t.mesh) z), G x ≤ 4*G x := by
      intro x
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast g4 x) _
    calc _ ≤ ENNReal.ofReal C₃*(4*ENNReal.ofReal (C₄*P₀)) := by
          refine mul_le_mul_right ((Finset.sum_le_sum fun x _ => e2 x).trans ?_) _
          rw [← Finset.mul_sum]
          exact mul_le_mul_right hG _
      _ = _ := by
          rw [zero_add,ENNReal.ofReal_mul hC₄.le,ENNReal.ofReal_mul hC₃.le,
            ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
          ring
  have hrem' : finalRemoval (D.terminal false).data (projected K f i) u ν 0 ≤
      ENNReal.ofReal C₂*ENNReal.ofReal P₀ := by
    rw [pow_zero,mul_one] at hrem
    refine hrem.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact div_le_self hP₀ hb
  have h := gapLast_scalar hC₀.le hC₂.le (by positivity) v2 p2 step
    ((add_le_add le_rfl zero_le).trans
      (gapRemoval_split (D.terminal false).data (projected K f i) u ν)) hrem'
  rw [← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end SigmaModel
