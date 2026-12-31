module

public import SigmaModel.Statements.Grad.ResponseParts
public import SigmaModel.Proofs.Grad.ResponseMean.Estimate
public import SigmaModel.Proofs.Grad.CoordinateMoments.Proof
public import SigmaModel.Proofs.Stiff.Taylor.Quartic

/-!
# GradResponseMean
The mean of the response gains one power of the local scale: test against constants.
P2:L3169–3178 (statement P2:L3193–3202 of the division), from the open inputs `GradSourceBound`
(P2:L3150–3170), `GradResponseNorm` (P2:L3167), `GradCoordinateMoments` (P2:L3131) and
`GradTaylorJetsLaw` (e.grad.rem, P2:L3128). All four are used at one rate `α₀`, where the local
scales are bounded; they grow as the rate falls, which gives the bound at smaller rates.
-/

public section

namespace SigmaModel

open MeasureTheory Finset Matrix
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.GradCoordinateMoments
open scoped ENNReal NNReal

namespace GradResponseMean

theorem edgeAverage_anti {R : ℕ} [NeZero R] {F : Type*} [NormedAddCommGroup F] {α α' : ℝ}
    (h : α' ≤ α) (v : Site R R → F) (x : Site R R) :
    edgeAverage α v x ≤ edgeAverage α' v x := by
  refine sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _)

/-- The local scales and the edge averages of the generator, where the former are bounded. -/
theorem scales {g : Grid} {d : ℕ} (D : ConditionalData g d) (V : Config g.Y (d+1))
    (w : g.Y → Amb (d+1)) {α : ℝ} (hα : 0 ≤ α) (hb : 1 ≤ D.b)
    (hsmall : ∀ x : g.X, edgeAverage α (Bg.ambientConfig V) (g.index x) ≤ 1) :
    Scales g α (localScale D α V) (fun x => edgeAverage α (generator V w) (g.index x)) := by
  have hb0 : 0 ≤ D.b ^ (-(1/2 : ℝ)) := Real.rpow_nonneg (le_trans zero_le_one hb) _
  refine ⟨hα, fun x => add_nonneg hb0 (GradCoordinateMoments.edgeAverage_nonneg _ _ _),
    fun x => ?_, fun x => GradCoordinateMoments.edgeAverage_nonneg _ _ _, fun x y => ?_,
    fun x y => edgeAverage_shift hα _ _ _⟩
  · have h1 : D.b ^ (-(1/2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
    exact (add_le_add h1 (hsmall x)).trans_eq one_add_one_eq_two
  · unfold localScale
    rw [mul_add]
    refine add_le_add ?_ (edgeAverage_shift hα _ _ _)
    exact le_mul_of_one_le_left hb0
      (Real.one_le_exp (mul_nonneg hα (blockDist_nonneg _ _)))

/-- The compression of the precision has an inverse with exponential decay. -/
theorem exists_compressed_inverse {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {M : ℕ → ℝ} {M' p a B γ csp : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hfield : Field D V E)
    (hin : GradRegularInput D M M' p a B γ csp V E) :
    ∃ N : Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ, N * compressed D E = 1 ∧
      ∀ c c', |N c c'| ≤ 2 * (γ / (g.L : ℝ)^2)⁻¹ *
        Real.exp (-(min a (Real.sqrt (γ / (g.L : ℝ)^2 / (2 * ((d : ℝ) * B + 1))))) *
          ((siteDist c.1 c'.1 : ℝ) / g.L)) := by
  obtain ⟨hleg, -, -, -, hprec, -⟩ := hin
  obtain ⟨htr, hlow, hrow, -, -, -⟩ := hprec
  have hL1 : (1 : ℝ) ≤ g.L := by
    have := hleg.2.1
    exact_mod_cast (by omega : 1 ≤ g.L)
  have hL0 : (0 : ℝ) < g.L := lt_of_lt_of_le zero_lt_one hL1
  have hsymm : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x :=
    fun x y => congrFun₂ htr y x
  have hdist0 (x : g.X) : (siteDist x x : ℝ) / g.L = 0 := by
    rw [(Bg.PathGeometry.dist_zero_iff x x).mpr rfl, Nat.cast_zero, zero_div]
  have hdists (x y : g.X) : (siteDist x y : ℝ) / g.L = (siteDist y x : ℝ) / g.L := by
    rw [Bg.PathGeometry.dist_comm]
  have hdistt (x y z : g.X) : (siteDist x z : ℝ) / g.L ≤
      (siteDist x y : ℝ) / g.L + (siteDist y z : ℝ) / g.L := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Bg.PathGeometry.dist_triangle x y z) (Nat.cast_nonneg _)
  obtain ⟨hdet, hb'⟩ := abs_inv_apply_le_exp (a := a) (γ := γ / (g.L : ℝ)^2)
    (M := (d : ℝ) * B) ha (by positivity) (by positivity) (EuclidCoord g.X d)
    (fun c c' => (siteDist c.1 c'.1 : ℝ) / g.L) (fun c => hdist0 c.1)
    (fun c c' => hdists c.1 c'.1) (fun c c' c'' => hdistt c.1 c'.1 c''.1) (compressed D E)
    (compressed_symm hsymm) (compressed_lower hfield hlow) (compressed_moment hfield hL1 hrow)
  exact ⟨(compressed D E)⁻¹, nonsing_inv_mul _ hdet, hb'⟩

end GradResponseMean

open GradResponseMean in
/-- The mean of the response gains one power of the local scale (P2:L3169–3178). -/
theorem GradResponseMean.proof_of (h₁ : GradSourceBound.Stmt) (h₂ : GradResponseNorm.Stmt)
    (h₃ : GradCoordinateMoments.Stmt) (h₄ : GradTaylorJetsLaw.Stmt) :
    GradResponseMean.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₁, τ₁, c₁, hα₁, hτ₁, hc₁, source⟩ :=
    h₁ d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₂, τ₂, hα₂, hτ₂, norm⟩ := h₂ d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₃, τ₃, C₃, hα₃, hτ₃, hC₃, moments⟩ :=
    h₃ d L hd hL trunc M M' p a B γ csp 1 ha hB hγ hcsp one_pos
  obtain ⟨α₄, c₄, τ₄, hα₄, hc₄, hτ₄, law⟩ :=
    h₄ d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set γ' := γ / (L : ℝ)^2 with hγ'
  have hγ'0 : 0 < γ' := by positivity
  set ρ := min a (Real.sqrt (γ' / (2 * ((d : ℝ) * B + 1)))) with hρ
  have hρ0 : 0 < ρ := lt_min ha (Real.sqrt_pos.mpr (by positivity))
  set c := min c₁ c₄ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₄
  set α := min α₁ (min α₂ (min α₃ (min α₄ (min (c/4) (ρ/16))))) with hαdef
  have hα0 : 0 < α := lt_min hα₁ (lt_min hα₂ (lt_min hα₃ (lt_min hα₄
    (lt_min (by positivity) (by positivity)))))
  have hA1 : α ≤ α₁ := min_le_left _ _
  have hA2 : α ≤ α₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hA3 : α ≤ α₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hA4 : α ≤ α₄ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hA5 : α ≤ c/4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hA6 : α ≤ ρ/16 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨C₁, hC₁, source⟩ := source α hα0 hA1 2 le_rfl
  obtain ⟨C₂, hC₂, norm⟩ := norm α hα0 hA2 2 le_rfl
  obtain ⟨C₄, hC₄, law⟩ := law α hα0 hA4 2 le_rfl
  obtain ⟨S₀, hS₀1, hS₀⟩ := CompactLocalCentres.exp_siteDist_sum
    (a := ρ / (2 * L)) (by positivity)
  obtain ⟨S₁, hS₁1, hS₁⟩ := CompactLocalCentres.exp_siteDist_sum (a := c/2) (by positivity)
  obtain ⟨Ct, hCt, hedge⟩ := exists_edgeAverage_le hα0
  set S := ((L : ℝ) + 1)^2 * S₁ with hSdef
  have hS0 : 0 ≤ S := mul_nonneg (sq_nonneg _) (zero_le_one.trans hS₁1)
  have hS₀0 : 0 ≤ S₀ := zero_le_one.trans hS₀1
  set KN := 2 * γ'⁻¹ with hKN
  have hKN0 : 0 ≤ KN := by positivity
  set CS := C₁ + 2 * C₁ * C₃ * S with hCSdef
  have hCS0 : 0 ≤ CS := by positivity
  set C := (d : ℝ) * (KN * (CS + 2 * C₄ * C₂ * (d * S)) * (Real.exp (6 * α) * (d * S₀)))
    with hCdef
  have hC0 : 0 ≤ C := by positivity
  set τ₀ := min τ₁ (min τ₂ (min τ₃ (min τ₄ (min (1 / (4 * (L : ℝ))) (min (1/2) (1/Ct))))))
    with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min hτ₁ (lt_min hτ₂ (lt_min hτ₃ (lt_min hτ₄
    (lt_min (by positivity) (lt_min (by norm_num) (by positivity))))))
  refine ⟨α, τ₀, C + 1, hα0, hτ₀0, by positivity, fun α' _ hα' τ hτ hττ => ?_⟩
  simp only [hτ₀, le_min_iff] at hττ
  obtain ⟨t1, t2, t3, t4, tL, t12, tC⟩ := hττ
  obtain ⟨b₁, hb₁, source⟩ := source τ hτ t1
  obtain ⟨b₂, -, norm⟩ := norm τ hτ t2
  obtain ⟨b₃, -, moments⟩ := moments α hα0 hA3 τ hτ t3
  obtain ⟨b₄, -, law⟩ := law τ hτ t4
  refine ⟨max b₁ (max b₂ (max b₃ b₄)), le_max_of_le_left hb₁,
    fun g D hgL hDτ hDt hb V hV E hin w hw u hum hu x => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨hbb₁, hbb₂, hbb₃, hbb₄⟩ := hb
  have hb1 : 1 ≤ D.b := hb₁.trans hbb₁
  have hb0 : 0 < D.b := lt_of_lt_of_le zero_lt_one hb1
  have hfield : Field D V E := field_of_input hin (hDτ ▸ hτ) (hDτ ▸ t12)
    (by rw [hDτ, hgL]; exact tL)
  have hgL' : (g.L : ℝ) = L := by exact_mod_cast hgL
  obtain ⟨N, hN, hNb₀⟩ := exists_compressed_inverse ha hB hγ hfield hin
  have hNb (c c' : EuclidCoord g.X d) :
      |N c c'| ≤ KN * Real.exp (-ρ * ((siteDist c.1 c'.1 : ℝ) / g.L)) := by
    refine (hNb₀ c c').trans_eq ?_
    rw [hKN, hρ, hγ', hgL']
  have hin' := hin
  obtain ⟨hleg, -, -, -, hprec, -, -, -, -, -, -, -, hpot, -⟩ := hin'
  have hsymm : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x :=
    fun x y => congrFun₂ hprec.1 y x
  have : IsProbabilityMeasure (euclidLaw D.b (D.W V E)) :=
    (EuclidNormalize.proof d _ D.b (D.W V E) hb0 hpot).2.2.1
  have hsmall (x : g.X) : edgeAverage α (Bg.ambientConfig V) (g.index x) ≤ 1 := by
    refine (hedge g.coarse (d+1) τ hτ.le V hV (g.index x)).trans ?_
    refine (mul_le_mul_of_nonneg_left tC hCt.le).trans_eq ?_
    field_simp
  have hs := scales D V w hα0.le hb1 hsmall
  have hS (x : g.X) : ∑ y, Real.exp (-(c / 2) * blockDist g x y) ≤ S := by
    refine (ConditionalTaylor.sum_block_le g hleg
      (fun Y => Real.exp (-(c / 2) * siteDist (g.index x) Y))
      (fun _ => Real.exp_nonneg _)).trans ?_
    rw [hSdef, hgL']
    exact mul_le_mul_of_nonneg_left (hS₁ g.coarse (g.index x)) (sq_nonneg _)
  have hS₀' (x : g.X) : ∑ w, Real.exp (-(ρ / 2) * ((siteDist x w : ℝ) / g.L)) ≤ S₀ := by
    refine le_of_eq_of_le (sum_congr rfl fun w _ => ?_) (hS₀ g.fine x)
    rw [hgL']
    ring_nf
  have hdecay {c' : ℝ} (hcc : c ≤ c') (x y : g.X) :
      Real.exp (-c' * siteDist (g.index x) (g.index y)) ≤
        Real.exp (-c * blockDist g x y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcc) (Nat.cast_nonneg _))
  have hmom := (moments g D hgL hDτ hDt hbb₃ V hV E hin).1
  have hsource (c0 : EuclidCoord g.X d) :
      |∫ z, euclidGrad (dotPotential D V E w) z c0 ∂euclidLaw D.b (D.W V E)| ≤
        CS * localScale D α V c0.1 ^ 2 * edgeAverage α (generator V w) (g.index c0.1) := by
    obtain ⟨-, K, hK, hrest⟩ := source g D hgL hDτ hDt hbb₁ V hV E hin w hw
    refine abs_integral_source_le (c := c) (CK := C₁) (CM := C₃) (S := S) hs (by linarith) hS
      hC₁.le hC₃.le
      (f := fun z => euclidGrad (dotPotential D V E w) z) c0.1 (K c0.1) (fun y => ?_)
      (by simpa only [ENNReal.coe_ofNat] using (hrest c0.1).1) (hrest c0.1).2
      (fun y => (hmom y).1) (fun y => (hmom y).2) c0.2
    exact (hK c0.1 y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hdecay (min_le_left _ _) _ _) hC₁.le) (hs.t_nonneg _))
  have hjet (e c0 : EuclidCoord g.X d) :
      MemLp (jetTwo D V E e c0) 2 (euclidLaw D.b (D.W V E)) ∧
        euclidLp (euclidLaw D.b (D.W V E)) 2 (jetTwo D V E e c0) ≤
          C₄ * localScale D α V c0.1 ^ 2 * Real.exp (-c * blockDist g c0.1 e.1) := by
    obtain ⟨hm, hle⟩ := law g D hgL hDτ hDt hbb₄ V hV E hin 2 one_le_two (by norm_num)
      ![Sum.inl e.1, Sum.inl c0.1] c0.1 ⟨1, rfl⟩
      ![(EuclideanSpace.single e.2 1, 0), (EuclideanSpace.single c0.2 1, 0)]
      (fun i => by fin_cases i <;> simp [PiLp.norm_single])
    have hm' : MemLp (jetTwo D V E e c0) ((2 : ℝ≥0) : ℝ≥0∞) (euclidLaw D.b (D.W V E)) := hm
    refine ⟨by simpa only [ENNReal.coe_ofNat] using hm', hle.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₄.le (sq_nonneg _))
    have hdiam : blockDist g c0.1 e.1 ≤
        (diameter (Stiff.blockLabel g ∘ ![Sum.inl e.1, Sum.inl c0.1]) : ℝ) := by
      unfold blockDist
      exact_mod_cast CompactLocalCentres.siteDist_le_diameter
        (Stiff.blockLabel g ∘ ![Sum.inl e.1, Sum.inl c0.1]) 1 0
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hdiam hc₄.le
    have h2 := mul_le_mul_of_nonneg_right (min_le_right c₁ c₄) (blockDist_nonneg c0.1 e.1)
    rw [← hc] at h2
    linarith
  have hresp (y : g.X) : MemLp (fun z => euclidSite (u z) y) 2 (euclidLaw D.b (D.W V E)) ∧
      euclidLp (euclidLaw D.b (D.W V E)) 2 (fun z => euclidSite (u z) y) ≤
        C₂ * localScale D α V y * edgeAverage α (generator V w) (g.index y) := by
    have h := norm g D hgL hDτ hDt hbb₂ V hV E hin w hw u hum hu y
    exact ⟨by simpa only [ENNReal.coe_ofNat] using h.1, h.2⟩
  obtain ⟨dr, hsol⟩ := hu
  have hmain := norm_integral_response_le (α := α) (S := S) (cJ := c) (CJ := C₄) (CU := C₂)
    (CS := CS) (S₀ := S₀) (ρ := ρ) (KN := KN) hfield hleg hsymm hb0 hpot
    (by linarith) hKN0 N hN hNb hS₀' hsol hs (by linarith) hS hC₄.le hC₂.le hCS0 hjet hresp
    hsource x
  have hl0 := hs.l_nonneg x
  have ht0 := hs.t_nonneg x
  have hl : localScale D α V x ≤ localScale D α' V x := localScale_anti hα' x
  refine hmain.trans ?_
  exact mul_le_mul (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (pow_le_pow_left₀ hl0 hl 2) (sq_nonneg _) (by positivity))
    (edgeAverage_anti hα' _ _) ht0 (mul_nonneg (by positivity) (sq_nonneg _))

end SigmaModel
