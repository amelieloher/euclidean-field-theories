module

public import SigmaModel.Proofs.Cal.CancelContraction.ChildAligned
public import SigmaModel.Proofs.Cal.CancelContraction.Coarse
public import SigmaModel.Proofs.Cal.CancelContraction.Budget
public import SigmaModel.Proofs.Cal.CancelContraction.Retraction

/-!
# One unpinned contraction step, P2:L4930–4961
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Cal Stiff Bg Grad MeasureTheory

private theorem clip_factor_bound {s : Schedule} {hs : s.Valid} {i : Fin s.J} {m : ℕ}
    (x : (s.grid hs true i).X) {Q : ℝ} (hQ : 0 ≤ Q) :
    1 + 24*Q*m*(internalBonds hs i.castSucc x m).card ≤ (1+192*Q)*(1+(m : ℝ))^3 := by
  let p := 1+(m : ℝ)
  have hp : 1 ≤ p := le_add_of_nonneg_right (Nat.cast_nonneg m)
  have hm : (m : ℝ) ≤ p := by dsimp [p]; linarith
  have hcard := (patch_counts (hs := hs) (i := i.castSucc) x m).2
  calc
    _ ≤ 1 + 24*Q*p*(8*p^2) := by gcongr
    _ ≤ _ := by
      change _ ≤ (1+192*Q)*p^3
      nlinarith only [one_le_pow₀ hp (n := 3)]

private theorem retracted_velocity_bound {s : Schedule} {hs : s.Valid} {i : Fin s.J} {l m : ℕ}
    {S : SmoothTests s l} {i₀ i₁ : Fin (s.J+1)}
    (hgeo : S.Geometry i₀ i₁ m) (h₀ : i₀ ≤ i.succ) (h₁ : i.succ ≤ i₁)
    (y : s.LevelSite true i.succ) (w : s.LevelSite true i.succ → Amb s.n)
    (hw : ∀ z, ‖w z‖ ≤ 1+(siteDist z y : ℝ)) :
    ∀ z, ‖(w ∘ S.retraction i.succ y) z‖ ≤ 1+2*(m : ℝ) := by
  have := s.levelNeZero hs true i.succ
  intro z
  have hmem := (hgeo i.succ h₀ h₁ y z).1
  have hdist : (siteDist (S.retraction i.succ y z) y : ℝ) ≤ 2*m := by
    rw [Bg.PathGeometry.dist_comm]
    exact_mod_cast ChainConditional.siteDist_le_of_mem_ball hmem
  exact (hw _).trans (add_le_add le_rfl hdist)

/-- Scale inequalities and rank bounds used for one contraction step. -/
structure StepBudget (n l m L : ℕ) (b τ η A K CR CH Q : ℝ) : Prop where
  strength : 1 ≤ b
  moments : 0 < K
  generator : 0 < A
  rotation : 0 < CR
  harmonic_pos : 0 < CH
  mask : 0 ≤ Q
  relative : A / (L : ℝ) ≤ 1/4
  predicted : b^(-(1/4 : ℝ)) ≤ η
  chart : 3*b^(-(1/4 : ℝ)) < τ
  patch : 100*m*b^(-(1/4 : ℝ)) ≤ 1
  derivative_error :
    (1+12*CR*A+40*(1+192*Q)*K+8*K)*((1+(m : ℝ))^6*b^(-(1/4 : ℝ))) ≤ 1/8
  alignment_error : CH*((8*(1+192*Q)+4*CH)*K*(1+(m : ℝ))^5*b^(-(1/2 : ℝ))) ≤ 1/8
  readout : (∀ e q : Sph n, ‖harmonic l (e : Amb n) - harmonic l q‖ ≤ CH * ‖(e : Amb n) - q‖) ∧
    ∀ e : Sph n, ‖fderiv ℝ (harmonic l) (e : Amb n)‖ ≤ CH
  common : ∀ {X : Type} [Fintype X] (G : Config X n → SpinTensor n l)
    (q : Config X n) (M : Amb n →L[ℝ] Amb n) (hM : SpinSkew M),
    DifferentiableAt ℝ (normalizedExtension G) (ambientConfig q) →
    (∀ t, G (rotConfig (rotationExpIso M hM t) q) = tensorRot (rotationExpIso M hM t) (G q)) →
    ‖fderiv ℝ (normalizedExtension G) (ambientConfig q) (fun z => M (q z))‖ ≤ CR*‖M‖*‖G q‖

variable {d L R mesh : ℕ} {H β D₀ : ℝ} {b : ℝ} {l m : ℕ}
local notation "sch" => Schedule.mk (d+1) L H β D₀ R mesh

local notation "ε" => b^(-(1/4 : ℝ))
local notation "θ" => b^(-(1/2 : ℝ))

/-- Contraction on a single coarse patch with all scale inequalities evaluated at
the initial strength. The relative velocity gain is independent of the harmonic rank. -/
theorem one_step (hv : Schedule.Valid sch) (j : Fin (Schedule.J sch)) :
    let s := sch
    let hs : s.Valid := hv
    let i : Fin s.J := j
    let g := s.grid hs true i
    ∀ {r : Rules} {D : Chain s hs} {S : SmoothTests s l}
    {mode : Option Bool} {i₀ i₁ : Fin (s.J+1)} {B : ℝ}
    {child : ∀ j : Fin s.J, s.LevelSite true j.succ → s.LevelSite true j.castSucc}
    (χ : PassProfile 1 2) {F : TensorTests s l}
    (_hgeo : S.Geometry i₀ i₁ m) (_hrec : S.Recursive D r χ mode child i₀ i₁ m ε F)
    (_hreg : S.Regular hs mode i₀ i₁ m ε B) (_h₀ : i₀ < i.castSucc) (_h₁ : i.succ ≤ i₁)
    (_hchild : mode = none → ∀ j y, (s.grid hs true j).index (child j y) = y)
    (_hφ : IsBump r.φ) (_hg : g.Legal) (_hL : 10 ≤ g.L) (y : s.LevelSite true i.succ)
    {W : ConditionalData g d} {T η A K CR CH Q a c₀ : ℝ}
    (_hready : ReadyLaw W T η A K) (_hres : ∀ V, compactResidual W V = residual D r i V)
    (_hscale : StepBudget (d+1) l m g.L b W.tests.τ η A K CR CH Q)
    (_hbW : b/T ≤ W.b) (_ha : 0 ≤ a) (_hc : 0 ≤ c₀)
    (_hf : ∀ x ∈ children s hs mode child i y,
      FineTest hs S χ i.castSucc x m ε a (1+24*Q*m*(internalBonds hs i.castSucc x m).card))
    (_hcoeff : ∀ x ∈ children s hs mode child i y, |S.coeff i.castSucc x| ≤ c₀),
    S.derivativeLe hs i.succ y m ε (a/2+(CH*(A+2)+1)*c₀) ∧
      ∀ x ∈ children s hs mode child i y, |S.coeff i.succ y-S.coeff i.castSucc x| ≤
        ((8*(1+192*Q)+4*CH)*K*(1+(m : ℝ))^5*θ)*(a+c₀) := by
  intro s hs i g r D S mode i₀ i₁ B child χ F hgeo hrec hreg h₀ h₁ hchild hφ hg hL y
    W T η A K CR CH Q a c₀ hready hres hscale hbW ha hc hf hcoeff
  obtain ⟨hb, hK, hA, hCR, hCH, hQ, hk, hεη, hετ, hsize, hbudget, hebudget, hH, hR⟩ := hscale
  have := s.levelNeZero hs true i.succ
  have := s.levelNeZero hs true i.castSucc
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _
  have hθ : 0 ≤ θ := by positivity
  have hθeq : θ = ε^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hb)]
    norm_num
  obtain ⟨hW, hindex, hzero, hW₁⟩ := children_weights (s := s) (hs := hs) (i := i) (r := r)
    (mode := mode) (child := child) y hφ hg hL hchild
  let p := S.retraction i.succ y
  let J (x : g.X) (V : Level s true i.succ) :=
    ∫ q : Level s true i.castSucc, S.cutoff hs χ i.castSucc x m ε q ∂compactResidual W V
  have heq (V : Level s true i.succ) (hV : cancelGood i.succ y m ε V) :
      S.f i.succ y V = ∑ x ∈ children s hs mode child i y,
        CalCancelRecursion.weight s hs r.φ mode child i y x • J x (V ∘ p) := by
    refine (recursive_children_sum (s := s) (hs := hs) (r := r)
      i y χ hrec h₀ h₁ hzero V hV).trans ?_
    apply Finset.sum_congr rfl
    intro x hx
    exact congrArg (fun μ : Measure (Level s true i.castSucc) => _ •
      ∫ q, S.cutoff hs χ i.castSucc x m ε q ∂μ) (hres (V ∘ p)).symm
  refine coarse_from_children (s := s) (hs := hs) (r := r) (mode := mode) (child := child)
    (i := i) y h₀ h₁ hreg hε hsize (fun x V => J x (V ∘ p))
    (A := A) ha hc hCH.le (by positivity) hH.2 hebudget hW hW₁ heq ?_ hcoeff ?_
  · intro e x hx
    have hv := child_aligned hs i hready (show 1 ≤ 1+24*Q*m*(internalBonds hs i.castSucc x m).card
      from le_add_of_nonneg_right (by positivity)) ha hCH.le hH.1
      (hcoeff x hx) (hf x hx) hb hbW hsize
      (by linarith : 0 < W.tests.τ) e
    refine hv.trans ?_
    exact alignment_budget (by positivity) (by positivity) (by positivity) hK.le hCH.le ha hc hθ
      (by positivity) (patch_counts (hs := hs) (i := i.castSucc) x m).1
      (clip_factor_bound (s := s) (hs := hs) (i := i) x hQ)
  · intro V hV w hw x hx
    have h₀' : i₀ ≤ i.succ := h₀.le.trans (show i.castSucc ≤ i.succ from Nat.le_succ _)
    obtain ⟨hshort, htan⟩ := SmoothTests_retraction_bounds (hs := hs) hgeo h₀' h₁ y V hε.le hV
    have hV' : V ∘ p ∈ chart W.tests.τ := fun e => (hshort e).trans_lt hετ
    have hw' : ∀ z, ‖(w ∘ p) z‖ ≤ 1+(siteDist (g.index x) z : ℝ) := by
      intro z
      have hi' : g.index x = y := hindex x hx
      have hd : siteDist (g.index x) z = siteDist z y :=
        (congrArg (fun t : g.Y => siteDist t z) hi').trans (Bg.PathGeometry.dist_comm y z)
      exact hd.symm ▸ (htan w hw z).2
    have hQx : 0 ≤ 1+24*Q*m*(internalBonds hs i.castSucc x m).card := by positivity
    have hcd := child_derivative hs i hready hA.le hQx hCR.le hCH.le ha hH.2 hR
      (hcoeff x hx) (hf x hx) hb hbW hεη (V ∘ p) hV' hshort (w ∘ p)
      (fun z => (htan w hw z).1) (by positivity : 0 ≤ 1+2*(m : ℝ))
      (retracted_velocity_bound (s := s) (hs := hs) (i := i) hgeo h₀' h₁ y w
        (fun z => (hw z).2)) hw'
    have hP : ContDiffAt ℝ 1 (normalizedExtension (J x)) (ambientConfig (V ∘ p)) := hcd.1
    refine ⟨contDiffAt_normalizedExtension_reindex p V (J x) hP, ?_⟩
    have hD := (hasFDerivAt_normalizedExtension_reindex p V (J x) _
      ((hP.differentiableAt one_ne_zero).hasFDerivAt)).fderiv
    rw [hD, ContinuousLinearMap.comp_apply]
    change ‖fderiv ℝ (normalizedExtension (J x)) (ambientConfig (V ∘ p)) (w ∘ p)‖ ≤ _
    refine hcd.2.trans ?_
    rw [hθeq]
    exact derivative_budget (by positivity) hQx (by positivity) hK.le hA.le hCR.le hCH.le ha hc
      hε (by positivity) hk (by positivity) (patch_counts (hs := hs) (i := i.castSucc) x m).1
      (clip_factor_bound (s := s) (hs := hs) (i := i) x hQ) hbudget

end SigmaModel.CalCancelContraction







