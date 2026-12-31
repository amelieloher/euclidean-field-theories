module

public import SigmaModel.Proofs.Del.Insertion.Cost
public import SigmaModel.Proofs.Del.Insertion.Pair

/-!
# One face of p.del.insert
The comparison for one coarse face, one child and fixed phases, and the sum over the faces.
P2:L4049-4066.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open SigmaModel.DelDiskChange
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelInsertion

theorem smul_mono {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : ℝ≥0∞} (h : a ≤ b) :
    a • μ ≤ b • μ := by
  refine Measure.le_iff.2 fun s _ => ?_
  rw [Measure.smul_apply,Measure.smul_apply]
  exact mul_le_mul_left h _

/-- One coarse face, one child, fixed phases and sign. -/
theorem face_bound {g : Grid} [LinearOrder g.TestLabel] {t : Tests} (hT0 : 0 < t.T)
    (W : ConditionalData g 2) (p₀ : StepData g.X g.Y g.Y g.TestLabel 3)
    (μ' : Measure (Config g.Y 3)) (μ : Measure (Config g.X 3))
    (Pi : Kernel (Config g.Y 3) (Config g.X 3)) (hPi : μ'.bind Pi = μ)
    (hsup' : ∀ᵐ V ∂μ', V ∈ chart t.τ ∧ Ecut t.rate V < 3*t.T)
    (hsup : ∀ᵐ q ∂μ, q ∈ chart t.τ ∧ Ecut t.rate q < 3*t.T)
    (hPiV : ∀ V ∈ chart t.τ, Pi V =
      (compactResidual W V).bind fun q => (p₀.weights ∅).reverse (q,V))
    (F' : Config g.Y 3 → ℂ) (F : Config g.X 3 → ℂ)
    (hF' : ∀ V ∈ chart t.τ, F' V = projectedTest W p₀ F V)
    (hFm : Measurable F) {M : ℝ} (hFb : ∀ q, ‖F q‖ ≤ M) (hFt : boundedTest F)
    (hFs : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart t.τ)))
    (cost : Config g.Y 3 → ℝ) (hcost : AEMeasurable (fun V => ENNReal.ofReal (cost V)) μ')
    (Sstar : Config g.Y 3 → Config g.X 3) (A W' : Finset g.Y) (w : ℕ) {acc k₁ k₂ kp : ℝ}
    (hkp : 0 ≤ kp)
    (hκ : ∃ κ : Kernel (Config g.Y 3 × Config g.Y 3) (Config g.X 3 × Config g.X 3),
      IsMarkovKernel κ ∧ ∀ V V', Ecut t.rate V < 8*t.T → Ecut t.rate V' < 8*t.T →
        agreesOff A V V' →
        (∀ᵐ z ∂κ (V,V'), (∀ x, g.index x ∉ neighbourhood A w → z.1 x = z.2 x) ∧
          ∀ x, g.index x ∈ W' →
            dist (z.1 x) (Sstar V x) ≤ acc ∧ dist (z.2 x) (Sstar V' x) ≤ acc) ∧
        (κ (V,V')).map Prod.fst ≤ ENNReal.ofReal k₁ •
          ((compactResidual W V).bind fun q => (p₀.weights ∅).reverse (q,V)) ∧
        (κ (V,V')).map Prod.snd ≤ ENNReal.ofReal k₂ •
          ((compactResidual W V').bind fun q => (p₀.weights ∅).reverse (q,V')) ∧
        ∀ f : Config g.X 3 → ℂ, Measurable f → boundedTest f →
          ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart t.τ)) → f = F →
          ‖projectedTest W p₀ f V-projectedTest W p₀ f V'-
            ∫ z, (f z.1-f z.2) ∂κ (V,V')‖^2 ≤ kp*(cost V+cost V'))
    (I : Set (Config g.Y 3)) (hI : MeasurableSet I) (I' : Set (Config g.X 3))
    (hI' : MeasurableSet I') (T : Config g.Y 3 → Config g.Y 3) (hT : Measurable T)
    (S : Config g.X 3 → Config g.X 3) (hS : Measurable S) (hTA : ∀ V, agreesOff A V (T V))
    {c₃ c₄ : ℝ≥0∞} (h3 : (μ'.restrict I).map T ≤ c₃ • μ')
    (h4 : (μ.restrict I').map S ≤ c₄ • μ)
    (Sc : Set (Config g.X 3 × Config g.X 3)) (hSc : MeasurableSet Sc)
    (path : ∀ V ∈ I, Ecut t.rate V < 3*t.T → Ecut t.rate (T V) < 3*t.T →
      ∀ X X', Ecut t.rate X < 3*t.T → Ecut t.rate X' < 3*t.T →
      (∀ x, g.index x ∉ neighbourhood A w → X x = X' x) →
      (∀ x, g.index x ∈ W' → dist (X x) (Sstar V x) ≤ acc ∧
        dist (X' x) (Sstar (T V) x) ≤ acc) → X ∈ I' ∧ (S X,X') ∈ Sc) :
    ∃ ρ : Measure (Config g.X 3 × Config g.X 3),
      ρ.map Prod.fst ≤ (ENNReal.ofReal k₁*c₄) • μ ∧
      ρ.map Prod.snd ≤ (ENNReal.ofReal k₂*c₃) • μ ∧ (∀ᵐ z ∂ρ, z ∈ Sc) ∧
      ∫⁻ V in I, ENNReal.ofReal (‖F' (T V)-F' V‖^2) ∂μ' ≤
        ENNReal.ofReal (3/2)*(ENNReal.ofReal k₁*
          ∫⁻ x in I', ENNReal.ofReal (‖F (S x)-F x‖^2) ∂μ)+
        6*pairCost F ρ+6*((1+c₃)*(ENNReal.ofReal kp*∫⁻ V, ENNReal.ofReal (cost V) ∂μ')) := by
  obtain ⟨κ,hκm,hκ⟩ := hκ
  have hgood : ∀ᵐ V ∂μ'.restrict I, V ∈ I ∧ (V ∈ chart t.τ ∧ Ecut t.rate V < 3*t.T) ∧
      T V ∈ chart t.τ ∧ Ecut t.rate (T V) < 3*t.T := by
    have h1 : ∀ᵐ V ∂μ'.restrict I, T V ∈ chart t.τ ∧ Ecut t.rate (T V) < 3*t.T :=
      ae_of_ae_map (p := fun V => V ∈ chart t.τ ∧ Ecut t.rate V < 3*t.T) hT.aemeasurable
        (ae_mono h3 (Measure.ae_smul_measure hsup' _))
    filter_upwards [h1,ae_restrict_of_ae hsup',ae_restrict_mem hI] with V a b c
    exact ⟨c,b,a⟩
  have hEm : MeasurableSet {q : Config g.X 3 | Ecut t.rate q < 3*t.T} :=
    measurableSet_Ecut _ _
  have h38 : 3*t.T < 8*t.T := by linarith
  have key := kernel_pair (R := g.fine) μ' μ Pi hPi I T hT κ I' hI' S hS
    (ENNReal.ofReal_ne_top (r := k₁)) (ENNReal.ofReal_ne_top (r := k₂)) ?_ ?_ h3 h4
    {q | Ecut t.rate q < 3*t.T} hEm (hsup.mono fun q hq => hq.2) Sc hSc ?_ F' F hFm hFb
    (fun V => ENNReal.ofReal kp*ENNReal.ofReal (cost V)) (hcost.const_mul _) ?_
  · obtain ⟨ρ,r1,r2,r3,r4⟩ := key
    refine ⟨ρ,r1,r2,r3,?_⟩
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at r4
    exact r4
  · filter_upwards [hgood] with V hV
    rw [hPiV V hV.2.1.1]
    exact (hκ V (T V) (hV.2.1.2.trans h38) (hV.2.2.2.trans h38) (hTA V)).2.1
  · filter_upwards [hgood] with V hV
    rw [hPiV _ hV.2.2.1]
    exact (hκ V (T V) (hV.2.1.2.trans h38) (hV.2.2.2.trans h38) (hTA V)).2.2.1
  · filter_upwards [hgood] with V hV
    filter_upwards [(hκ V (T V) (hV.2.1.2.trans h38) (hV.2.2.2.trans h38) (hTA V)).1]
      with z hz hz1 hz2
    exact path V hV.1 hV.2.1.2 hV.2.2.2 z.1 z.2 hz1 hz2 hz.1 hz.2
  · filter_upwards [hgood] with V hV
    rw [hF' V hV.2.1.1,hF' _ hV.2.2.1]
    refine (ENNReal.ofReal_le_ofReal ((hκ V (T V) (hV.2.1.2.trans h38) (hV.2.2.2.trans h38)
      (hTA V)).2.2.2 F hFm hFt hFs rfl)).trans ?_
    rw [ENNReal.ofReal_mul hkp,← mul_add]
    exact mul_le_mul_right ENNReal.ofReal_add_le _

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- The sum over the faces and the average over the children. -/
theorem sum_faces (hF : DelChildFaces.Stmt) (D : Chain (r.schedule H β R) hs) (hL : 0 < L)
    (l : Fin (r.schedule H β R).J) (hleg : ((r.schedule H β R).grid hs false l).Legal)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ)
    (ψ : ℝ → ℝ) (ratio scale : ℝ) (frame : Sph 3 → Sph 3)
    (hm' : Measurable (projected K f l.succ)) (hm : Measurable (projected K f l.castSucc))
    (hsf' : SFinite ((D.laws false).LevelLaw r.t D.b l.succ))
    (hsf : SFinite ((D.laws false).LevelLaw r.t D.b l.castSucc))
    (Z : (r.schedule H β R).LevelSite false l.succ → ℝ≥0∞)
    (hT' : letI := (r.schedule H β R).levelNeZero hs false l.succ
      ∀ p, Measurable (fun z : Config ((r.schedule H β R).LevelSite false l.succ) 3 ×
        Sph 2 × Fin 2 => insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p)
          z.2.1 z.2.2 z.1))
    (hT : letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      ∀ p, Measurable (fun z : Config ((r.schedule H β R).LevelSite false l.castSucc) 3 ×
        Sph 2 × Fin 2 => insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p)
          z.2.1 z.2.2 z.1))
    (face : letI := (r.schedule H β R).levelNeZero hs false l.succ
      letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      ∀ p, ∀ x ∈ ((r.schedule H β R).grid hs false l).block p, ∀ s w w',
      ∫⁻ V in insertionEvent ratio scale p, ENNReal.ofReal (‖projected K f l.succ
          (insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p) w s V)-
          projected K f l.succ V‖^2) ∂(D.laws false).LevelLaw r.t D.b l.succ ≤
        2*∫⁻ q in insertionEvent (R := (r.schedule H β R).sideAt false l.castSucc)
            ratio scale x, ENNReal.ofReal (‖projected K f l.castSucc
          (insertionMap (R := (r.schedule H β R).sideAt false l.castSucc) ψ (ratio*scale)
            scale frame x (baseSite ratio scale x) w' s q)-
          projected K f l.castSucc q‖^2) ∂(D.laws false).LevelLaw r.t D.b l.castSucc+Z p) :
    letI := (r.schedule H β R).levelNeZero hs false l.succ
    Jcost (r := r) D ψ ratio scale frame K f l.succ ≤
      ENNReal.ofReal (2/(L : ℝ)^2)*Jcost (r := r) D ψ ratio scale frame K f l.castSucc+
        ∑ p, Z p := by
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  have := isProbabilityMeasure_sphUnif (n := 2) (by norm_num)
  have hL2 : (0:ℝ) < (L:ℝ)^2 := by positivity
  let y : (r.schedule H β R).LevelSite false l.castSucc → ℝ≥0∞ := fun x =>
    insertionCostOn ψ ratio scale frame (baseSite ratio scale)
      ((D.laws false).LevelLaw r.t D.b l.castSucc) (projected K f l.castSucc) {x}
  have one : ∀ p, insertionCostOn ψ ratio scale frame (baseSite ratio scale)
      ((D.laws false).LevelLaw r.t D.b l.succ) (projected K f l.succ) {p} ≤
        ENNReal.ofReal (2/(L:ℝ)^2)*∑ x ∈ ((r.schedule H β R).grid hs false l).block p, y x+
          Z p := by
    intro p
    refine average_children _ hL2 (by exact_mod_cast ((hF _ hleg).1 p).1) fun x hx => ?_
    refine (cost_swap (fun s w V => insertionMap ψ (ratio*scale) scale frame p
      (baseSite ratio scale p) w s V) (fun _ _ _ => rfl) (hT' p) _ hsf' hm').le.trans ?_
    refine (average_le' (sphUnif 2) (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (face p x hx)).trans ?_
    refine add_le_add (mul_le_mul_right ?_ _) le_rfl
    exact (cost_swap (R := (r.schedule H β R).sideAt false l.castSucc)
      (fun s w V => insertionMap ψ (ratio*scale) scale frame x (baseSite ratio scale x) w s V)
      (fun _ _ _ => rfl) (hT x) _ hsf hm).symm.le
  have e1 : Jcost (r := r) D ψ ratio scale frame K f l.succ = ∑ p,
      insertionCostOn ψ ratio scale frame (baseSite ratio scale)
        ((D.laws false).LevelLaw r.t D.b l.succ) (projected K f l.succ) {p} := cost_sum _ _
  have e2 : Jcost (r := r) D ψ ratio scale frame K f l.castSucc = ∑ x, y x := cost_sum _ _
  rw [e1,e2]
  refine (Finset.sum_le_sum fun p _ => one p).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_right (sum_children hF hleg y).le _) le_rfl

/-- One level, from the paired reverse law, the images, the paths and the balls. -/
theorem level_step (hF : DelChildFaces.Stmt) (D : Chain (r.schedule H β R) hs) (hL : 0 < L)
    (l : Fin (r.schedule H β R).J) (hleg : ((r.schedule H β R).grid hs false l).Legal)
    (hT0 : 0 < r.t.T) (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ)
    (ψ : ℝ → ℝ) (ratio scale : ℝ) (frame : Sph 3 → Sph 3)
    [LinearOrder ((r.schedule H β R).grid hs false l).TestLabel]
    (W : ConditionalData ((r.schedule H β R).grid hs false l) 2)
    (p₀ : StepData ((r.schedule H β R).grid hs false l).X ((r.schedule H β R).grid hs false l).Y
      ((r.schedule H β R).grid hs false l).Y ((r.schedule H β R).grid hs false l).TestLabel 3)
    (hm' : Measurable (projected K f l.succ)) (hm : Measurable (projected K f l.castSucc))
    (hsf' : SFinite ((D.laws false).LevelLaw r.t D.b l.succ))
    (hsf : SFinite ((D.laws false).LevelLaw r.t D.b l.castSucc))
    (hPi : ((D.laws false).LevelLaw r.t D.b l.succ).bind (K.steps l) =
      (D.laws false).LevelLaw r.t D.b l.castSucc)
    (hPiV : ∀ V : Config ((r.schedule H β R).grid hs false l).Y 3, V ∈ chart r.t.τ →
      K.steps l V = (compactResidual W V).bind fun q => (p₀.weights ∅).reverse (q,V))
    (hF' : ∀ V : Config ((r.schedule H β R).grid hs false l).Y 3, V ∈ chart r.t.τ →
      projected K f l.succ V = projectedTest W p₀ (projected K f l.castSucc) V)
    {M : ℝ} (hFb : ∀ q, ‖projected K f l.castSucc q‖ ≤ M)
    (hFt : letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      boundedTest (projected K f l.castSucc))
    (hFs : letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      ContDiffOn ℝ ∞ (normalizedExtension (projected K f l.castSucc))
        (ambientChart (chart r.t.τ)))
    (cost : ((r.schedule H β R).grid hs false l).Y →
      Config ((r.schedule H β R).grid hs false l).Y 3 → ℝ)
    (hcost : ∀ p, AEMeasurable (fun V => ENNReal.ofReal (cost p V))
      ((D.laws false).LevelLaw r.t D.b l.succ))
    (Sstar : Config ((r.schedule H β R).grid hs false l).Y 3 →
      Config ((r.schedule H β R).grid hs false l).X 3)
    (A W' : ((r.schedule H β R).grid hs false l).Y →
      Finset ((r.schedule H β R).grid hs false l).Y)
    (w : ((r.schedule H β R).grid hs false l).Y → ℕ) {acc k₁ k₂ kp : ℝ}
    (hk₁ : 3/2*k₁ ≤ 2) (hkp : 0 ≤ kp)
    (hκ : ∀ p, ∃ κ : Kernel (Config ((r.schedule H β R).grid hs false l).Y 3 ×
          Config ((r.schedule H β R).grid hs false l).Y 3)
        (Config ((r.schedule H β R).grid hs false l).X 3 ×
          Config ((r.schedule H β R).grid hs false l).X 3),
      IsMarkovKernel κ ∧ ∀ V V', Ecut r.t.rate V < 8*r.t.T → Ecut r.t.rate V' < 8*r.t.T →
        agreesOff (A p) V V' →
        (∀ᵐ z ∂κ (V,V'),
          (∀ x, ((r.schedule H β R).grid hs false l).index x ∉ neighbourhood (A p) (w p) →
            z.1 x = z.2 x) ∧
          ∀ x, ((r.schedule H β R).grid hs false l).index x ∈ W' p →
            dist (z.1 x) (Sstar V x) ≤ acc ∧ dist (z.2 x) (Sstar V' x) ≤ acc) ∧
        (κ (V,V')).map Prod.fst ≤ ENNReal.ofReal k₁ •
          ((compactResidual W V).bind fun q => (p₀.weights ∅).reverse (q,V)) ∧
        (κ (V,V')).map Prod.snd ≤ ENNReal.ofReal k₂ •
          ((compactResidual W V').bind fun q => (p₀.weights ∅).reverse (q,V')) ∧
        ∀ f' : Config ((r.schedule H β R).grid hs false l).X 3 → ℂ, Measurable f' →
          boundedTest f' →
          ContDiffOn ℝ ∞ (normalizedExtension f') (ambientChart (chart r.t.τ)) →
          f' = projected K f l.castSucc →
          ‖projectedTest W p₀ f' V-projectedTest W p₀ f' V'-
            ∫ z, (f' z.1-f' z.2) ∂κ (V,V')‖^2 ≤ kp*(cost p V+cost p V'))
    (hguard : letI := (r.schedule H β R).levelNeZero hs false l.succ
      CutoffGuards (R := (r.schedule H β R).sideAt false l.succ) (n := 3) r.t)
    (hguard' : letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      CutoffGuards (R := (r.schedule H β R).sideAt false l.castSucc) (n := 3) r.t)
    (hgeo' : letI := (r.schedule H β R).levelNeZero hs false l.succ
      ∀ p, Measurable (fun z : Config ((r.schedule H β R).LevelSite false l.succ) 3 ×
        Sph 2 × Fin 2 => insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p)
          z.2.1 z.2.2 z.1))
    (hgeo : letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      ∀ p, Measurable (fun z : Config ((r.schedule H β R).LevelSite false l.castSucc) 3 ×
        Sph 2 × Fin 2 => insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p)
          z.2.1 z.2.2 z.1))
    (hTA : letI := (r.schedule H β R).levelNeZero hs false l.succ
      ∀ p v s V, agreesOff (A p) V
        (insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p) v s V))
    {c₃ c₄ : ℝ≥0∞}
    (hIm' : letI := (r.schedule H β R).levelNeZero hs false l.succ
      ∀ (p : (r.schedule H β R).LevelSite false l.succ) v s,
      let μ := (D.laws false).LevelLaw r.t D.b l.succ
      let T := insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p) v s
      Measurable T ∧ (μ.restrict (insertionEvent ratio scale p)).map T ≤ c₃ • μ)
    (hIm : letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      ∀ (p : (r.schedule H β R).LevelSite false l.castSucc) v s,
      let μ := (D.laws false).LevelLaw r.t D.b l.castSucc
      let T := insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p) v s
      Measurable T ∧ (μ.restrict (insertionEvent ratio scale p)).map T ≤ c₄ • μ)
    (Q : ((r.schedule H β R).grid hs false l).Y → ℝ≥0∞)
    (Sc : ((r.schedule H β R).grid hs false l).Y →
      Set (Config ((r.schedule H β R).grid hs false l).X 3 ×
        Config ((r.schedule H β R).grid hs false l).X 3)) (hSc : ∀ p, MeasurableSet (Sc p))
    (path : letI := (r.schedule H β R).levelNeZero hs false l.succ
      letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      ∀ (p : (r.schedule H β R).LevelSite false l.succ) v s,
      ∀ V ∈ insertionEvent ratio scale p,
      let T := insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p) v s
      Ecut r.t.rate V < 3*r.t.T → Ecut r.t.rate (T V) < 3*r.t.T →
      ∀ X X' : Config ((r.schedule H β R).LevelSite false l.castSucc) 3,
      Ecut r.t.rate X < 3*r.t.T → Ecut r.t.rate X' < 3*r.t.T →
      (∀ x, ((r.schedule H β R).grid hs false l).index x ∉ neighbourhood (A p) (w p) →
        X x = X' x) →
      (∀ x, ((r.schedule H β R).grid hs false l).index x ∈ W' p →
        dist (X x) (Sstar V x) ≤ acc ∧ dist (X' x) (Sstar (T V) x) ≤ acc) →
      ∀ x ∈ ((r.schedule H β R).grid hs false l).block p,
        X ∈ insertionEvent (R := (r.schedule H β R).sideAt false l.castSucc) ratio scale x ∧
        ∀ v', (insertionMap (R := (r.schedule H β R).sideAt false l.castSucc) ψ (ratio*scale)
          scale frame x (baseSite ratio scale x) v' s X,X') ∈ Sc p)
    (balls : letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      ∀ p (ρ : Measure (Config ((r.schedule H β R).LevelSite false l.castSucc) 3 ×
        Config ((r.schedule H β R).LevelSite false l.castSucc) 3)),
      ρ.map Prod.fst ≤ (ENNReal.ofReal k₁*c₄) • (D.laws false).LevelLaw r.t D.b l.castSucc →
      ρ.map Prod.snd ≤ (ENNReal.ofReal k₂*c₃) • (D.laws false).LevelLaw r.t D.b l.castSucc →
      (∀ᵐ z ∂ρ, z ∈ Sc p) → pairCost (projected K f l.castSucc) ρ ≤ Q p) :
    letI := (r.schedule H β R).levelNeZero hs false l.succ
    Jcost (r := r) D ψ ratio scale frame K f l.succ ≤
      ENNReal.ofReal (2/(L : ℝ)^2)*Jcost (r := r) D ψ ratio scale frame K f l.castSucc+
        ∑ p : ((r.schedule H β R).grid hs false l).Y, (6*Q p+6*((1+c₃)*(ENNReal.ofReal kp*
          ∫⁻ V, ENNReal.ofReal (cost p V) ∂(D.laws false).LevelLaw r.t D.b l.succ))) := by
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  refine sum_faces hF D hL l hleg K f ψ ratio scale frame hm' hm hsf' hsf
    (fun p => 6*Q p+6*((1+c₃)*(ENNReal.ofReal kp*
      ∫⁻ V, ENNReal.ofReal (cost p V) ∂(D.laws false).LevelLaw r.t D.b l.succ))) hgeo' hgeo ?_
  intro p x hx s v v'
  obtain ⟨m1,m2⟩ := hIm' p v s
  obtain ⟨m3,m4⟩ := hIm x v' s
  obtain ⟨ρ,r1,r2,r3,r4⟩ := face_bound hT0 W p₀ ((D.laws false).LevelLaw r.t D.b l.succ)
    ((D.laws false).LevelLaw r.t D.b l.castSucc) (K.steps l) hPi
    (compact_support hguard _ _) (compact_support hguard' _ _) hPiV
    (projected K f l.succ) (projected K f l.castSucc) hF' hm hFb hFt hFs (cost p) (hcost p)
    Sstar (A p) (W' p) (w p) hkp (hκ p) (insertionEvent ratio scale p)
    (event_measurable _ _ _)
    (insertionEvent (R := (r.schedule H β R).sideAt false l.castSucc) ratio scale x)
    (event_measurable _ _ _) _ m1 _ m3 (hTA p v s) m2 m4 (Sc p) (hSc p)
    (fun V hV h1 h2 X X' h3 h4 h5 h6 => by
      obtain ⟨g1,g2⟩ := path p v s V hV h1 h2 X X' h3 h4 h5 h6 x hx
      exact ⟨g1,g2 v'⟩)
  refine r4.trans ?_
  rw [add_assoc]
  refine add_le_add ?_ (add_le_add (mul_le_mul_right (balls p ρ r1 r2 r3) _) le_rfl)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul_left ?_ _
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal hk₁

end SigmaModel.DelInsertion
