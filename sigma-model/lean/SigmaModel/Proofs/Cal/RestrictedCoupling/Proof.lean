module

public import SigmaModel.Statements.Cal.ForwardSteps
public import SigmaModel.Proofs.Cal.RestrictedCoupling.Many
public import SigmaModel.Proofs.Cal.RestrictedCoupling.NoiseObservation
public import SigmaModel.Proofs.Cal.RestrictedCoupling.ReferenceLaw
public import SigmaModel.Proofs.Cal.RestrictedCoupling.AppendLaw

/-!
# The coupling of the restricted forward step
`CalRestrictedCoupling`, P2:L4780–4793, from `CalFailureMany` and `CalOmissionMass`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

open Compact Stiff Cal Hist

theorem forLargeRules_of_forall {P : Cal.Rules → Prop} (h : ∀ r, r.Valid → P r) :
    ForLargeRules P := by
  unfold Cal.ForLargeRules
  intros
  refine ⟨2, le_rfl, ?_⟩
  intros
  refine ⟨1, one_pos, ?_⟩
  intros
  refine ⟨1, one_pos, ?_⟩
  intros
  exact h _ (by assumption)

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

theorem mem_inputWindow (tr : Transition s) (A : Finset (s.LevelSite true tr.target))
    (x : s.LevelSite true tr.source) (radius : ℕ) (c : Fin (s.J+1)) (hc : tr.coarse = c)
    [NeZero (s.sideAt true c)]
    (h : Cal.ancestor s true tr.source c x ∈
      Compact.neighbourhood (A.image (Cal.ancestor s true tr.target c)) radius) :
    x ∈ tr.inputWindow hs true A radius := by
  have := s.levelNeZero hs true tr.source
  subst hc
  unfold Transition.inputWindow descendants
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

theorem image_ancestor_self (hs : s.Valid) (i : Fin (s.J+1))
    (A : Finset (s.LevelSite true i)) : A.image (Cal.ancestor s true i i) = A := by
  have h : Cal.ancestor s true i i = fun x => x := funext (ancestor_self hs i)
  rw [h]
  exact Finset.image_id'

theorem disjoint_of_images (hs : s.Valid) (i c : Fin (s.J+1)) (hc : c = i)
    [NeZero (s.sideAt true c)] [NeZero (s.sideAt true i)]
    (A B : Finset (s.LevelSite true i)) (radius : ℕ)
    (h : Disjoint (Compact.neighbourhood (A.image (Cal.ancestor s true i c)) radius)
      (Compact.neighbourhood (B.image (Cal.ancestor s true i c)) radius)) :
    Disjoint (Compact.neighbourhood A radius) (Compact.neighbourhood B radius) := by
  subst hc
  rwa [image_ancestor_self hs, image_ancestor_self hs] at h

theorem mem_window_self (hs : s.Valid) (i : Fin (s.J+1)) [NeZero (s.sideAt true i)]
    (A : Finset (s.LevelSite true i)) (x : s.LevelSite true i) (radius : ℕ)
    (h : x ∈ Compact.neighbourhood A radius) :
    Cal.ancestor s true i i x ∈
      Compact.neighbourhood (A.image (Cal.ancestor s true i i)) radius := by
  rw [ancestor_self hs, image_ancestor_self hs]
  exact h

/-- A diameter measured at the terminal level bounds the diameter at a level of bounded
depth. -/
theorem setDiameter_le_spread (hs : s.Valid) (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal)
    (i : Fin (s.J+1)) [NeZero (s.sideAt true i)]
    [NeZero (s.sideAt true (Fin.last s.J))] (diam k : ℕ) (hk : depth i ≤ k)
    (A : Finset (s.LevelSite true i))
    (h : Hist.setDiameter (A.image (Cal.ancestor s true i (Fin.last s.J))) ≤ diam) :
    Hist.setDiameter A ≤ spread s.L diam k := by
  unfold Hist.setDiameter
  refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
  refine (dist_le_spread hleg diam _ i rfl x y ?_).trans (spread_mono _ _ hk)
  refine le_trans ?_ h
  unfold Hist.setDiameter
  refine le_trans ?_ (Finset.le_sup (Finset.mem_image_of_mem _ hx))
  exact Finset.le_sup (f := fun y' => siteDist (Cal.ancestor s true i (Fin.last s.J) x) y')
    (Finset.mem_image_of_mem _ hy)

/-- The strength of a level of bounded depth and the radii it allows. -/
theorem strength_bounds {r : Cal.Rules} (hC : r.ChainInput D) (hCL : 0 < r.CL)
    {C B b₀ H : ℝ} {P k radius : ℕ} (hC1 : 0 ≤ C) (hB : 0 ≤ B) (hb₀ : 1 ≤ b₀)
    (hH : b₀ ≤ H) (hsH : s.H = H)
    (hrad : ⌈B * logarithmic C P (r.CL*(H+k))⌉₊ ≤ radius)
    (hrad' : 4 * ⌈logarithmic C P (r.CL*(H+k))⌉₊ ≤ radius)
    (i : Fin (s.J+1)) (hk : depth i ≤ k) :
    b₀ ≤ D.b i.val ∧ B * logarithmic C P (D.b i.val) ≤ radius ∧
      4 * ⌈logarithmic C P (D.b i.val)⌉₊ ≤ radius := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hclock, -⟩ := hC
  have hi : i.val ≤ s.J := Nat.le_of_lt_succ i.isLt
  have hlow : b₀ ≤ D.b i.val := (hH.trans_eq hsH.symm).trans (hclock.2.2.1 _ hi)
  have hup : D.b i.val ≤ r.CL*(H+k) := by
    refine (hclock.2.2.2.2.1 _ hi).2.2.trans ?_
    rw [hsH]
    have : ((s.J - i.val : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_left (by linarith) hCL.le
  have h1 : 1 ≤ D.b i.val := hb₀.trans hlow
  have hlog : logarithmic C P (D.b i.val) ≤ logarithmic C P (r.CL*(H+k)) := by
    unfold logarithmic
    have h0 := Real.log_nonneg h1
    have h2 := Real.log_le_log (by linarith) hup
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC1
  refine ⟨hlow, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hlog hB).trans ?_
    exact (Nat.le_ceil _).trans (by exact_mod_cast hrad)
  · exact (Nat.mul_le_mul_left 4 (Nat.ceil_mono hlog)).trans hrad'

end SigmaModel.CalRestrictedCoupling

namespace SigmaModel

open Compact Stiff Cal Hist CalRestrictedCoupling

/-- `CalRestrictedCoupling` from the simultaneous mismatch estimate and the omission masses,
P2:L4780–4793. -/
theorem CalRestrictedCoupling.proof_of (many : CalFailureMany.Stmt)
    (omission : CalOmissionMass.Stmt) : CalRestrictedCoupling.Stmt := by
  refine forLargeRules_of_forall fun r hv => ?_
  have hv' := hv
  obtain ⟨hn, -, -, -, -, -, -, -, -, -, -, -, -, -, hCL, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hCm, hcD, hcP, -⟩ := hv'
  obtain ⟨B, c, b₀, hB, hc, hb₀, hmany⟩ :=
    many r.n hn r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
  obtain ⟨H₁, -, hom⟩ := omission r hv
  refine ⟨max b₀ H₁, hb₀.trans (le_max_left _ _), fun H hH k diam mult => ?_⟩
  obtain ⟨r₀, hr₀, hmany'⟩ := hmany (spread r.L diam k)
  have hat : ManyAt r.n r.Cmove r.Pmove r.cDrop r.cPath B c b₀ (spread r.L diam k) r₀ := hmany'
  let ℓ := logarithmic r.Cmove r.Pmove (r.CL*(H+k))
  refine ⟨c, hc, max r₀ (max ⌈B*ℓ⌉₊ (4 * ⌈ℓ⌉₊)), hr₀.trans (le_max_left _ _),
    fun radius hrad s hs D hsH E hE tr htr hsource htarget => ?_⟩
  intro m A hA Bw hdisj X
  have hr : r₀ ≤ radius := (le_max_left _ _).trans hrad
  have hrB : ⌈B*ℓ⌉₊ ≤ radius := ((le_max_left _ _).trans (le_max_right _ _)).trans hrad
  have hr4 : 4 * ⌈ℓ⌉₊ ≤ radius := ((le_max_right _ _).trans (le_max_right _ _)).trans hrad
  have hC := hE.1
  have hn' : s.n = r.n := hC.1
  have hL : s.L = r.L := hC.2.1
  rw [← hn'] at hat
  rw [← hL] at hat
  have hsn : 3 ≤ s.n := hs.1
  have hHb : b₀ ≤ H := (le_max_left _ _).trans hH
  have hH₁ : H₁ ≤ s.H := by rw [hsH]; exact (le_max_right _ _).trans hH
  have hbounds := strength_bounds (D := D) hC hCL (C := r.Cmove) (P := r.Pmove)
    (k := k) (radius := radius) (zero_le_one.trans hCm) hB.le hb₀ hHb hsH hrB hr4
  have hC' := hC
  obtain ⟨-, -, -, -, -, -, hist, -, hobs, -, -, hlevel, -⟩ := hC'
  have hleg : ∀ j : Fin s.J, (s.grid hs true j).Legal := fun j => (hobs true j).1
  have homit := hom s hs D hH₁ hC true
  have hlastne := s.levelNeZero hs true (Fin.last s.J)
  -- the appended and terminal observations
  have happ : ∀ (i : Fin (s.J+1)), depth i ≤ k →
      ∀ (f : Draws s true → VArray s true i), Measurable f →
      (∀ c : Core s true, (E.jointDraws c).map f = E.observe i (c.2 i)) →
      letI := s.levelNeZero hs true i
      letI := (E.appended i).order
      ∀ A : Fin m → Finset (s.LevelSite true i),
      (∀ a, (A a).Nonempty ∧ Hist.setDiameter
        ((A a).image (Cal.ancestor s true i (Fin.last s.J))) ≤ diam) →
      (∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3*radius))
        (Compact.neighbourhood (A b) (3*radius))) →
      ∃ (κ : ∀ a : Fin m, Kernel (Level s true i) (Config (A a) s.n))
        (μ : Measure ((Level s true i × Level s true i) × (∀ a, Config (A a) s.n)))
        (K : Kernel (Level s true i) (∀ a, Config (A a) s.n)),
        (∀ a, IsMarkovKernel (κ a)) ∧ IsMarkovKernel K ∧ IsProbabilityMeasure μ ∧
        μ.map Prod.fst =
          E.P.map (fun z => (z.v i, output (K := s.mesh) E.samplers (f z.2))) ∧
        μ.map (fun z => (z.1.1, z.2)) = E.P.map (Run.v i) ⊗ₘ K ∧
        (∀ v, K v = Measure.pi fun a => κ a v) ∧
        (∀ a q q', (∀ x, x ∈ Compact.neighbourhood (A a) (2*radius) → q x = q' x) →
          κ a q = κ a q') ∧
        (∀ I : Finset (Fin m), μ.real
          (⋂ a ∈ I, {z | Cal.restrictField (A a) z.1.2 ≠ z.2 a}) ≤
          Real.exp (-c*radius*I.card)) ∧
        ∀ a, ∀ v ∈ levelSupport D r.t true i, κ a v =
          (Cal.selectedOutput (E.appended i).data
            (Cal.selectNear (E.appended i).data (A a) radius) v).map
              fun z => Cal.restrictField (A a) z.1 := by
    intro i hi f hf hmarg
    have := s.levelNeZero hs true i
    let := (E.appended i).order
    intro A hA hdisj
    have happI := hE.2.1
    obtain ⟨hprop, hsm, -, hterm, hb, -⟩ := happI.2 i
    have hR : 3 ≤ s.sideAt true i := hs.2.2.2.2.2.2.2.2.1 true i (Nat.le_of_lt_succ i.isLt)
    have homA : Cal.OmissionMass (E.appended i).data := homit.2.2 E.appended happI i
    have hN := noise_end hterm (hlevel true i).1 (show 0 < s.n by omega) (D.b i.val)
      ((D.laws true).U i)
    have ho : Output (E.appended i).data (fun z => z.1) :=
      ⟨measurable_fst, fun W z z' hz x hx => hz (Sum.inl x) (by
        change (E.appended i).data.block x ∈ W
        rw [hterm.1]
        exact hx)⟩
    obtain ⟨hpair, hJ⟩ := output_law E hE i f hf hmarg
    obtain ⟨hb1, hb2, hb3⟩ := hbounds i hi
    rw [← hb] at hb1 hb2 hb3
    obtain ⟨κ, μ, K, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      many_step hat hsn hR hb1 hprop hsm homA hN ho hr hb2 hb3
        (A := A) (fun a => ⟨(hA a).1,
          setDiameter_le_spread hs hleg i diam k hi (A a) (hA a).2⟩) hdisj
        E.P (Run.v i) (fun z => output (K := s.mesh) E.samplers (f z.2)) hpair hJ
    refine ⟨κ, μ, K, h1, h2, h3, h4, h5, h6, fun a q q' hq => h7 a q q' fun x hx => hq x ?_,
      h8, h9⟩
    rwa [hterm.1] at hx
  cases tr with
  | backward i => exact htr.elim
  | forward i =>
    have := s.levelNeZero hs true i.succ
    have := s.levelNeZero hs true i.castSucc
    have : NeZero (s.grid hs true i).fine := (s.grid hs true i).fine_pos
    have : NeZero (s.grid hs true i).coarse := (s.grid hs true i).coarse_pos
    have hcoarse : (Transition.forward i : Transition s).coarse = i.succ :=
      max_eq_right (Fin.castSucc_lt_succ (i := i)).le
    have : NeZero (s.sideAt true (Transition.forward i : Transition s).target) :=
      s.levelNeZero hs true _
    have : NeZero (s.sideAt true (Transition.forward i : Transition s).coarse) :=
      s.levelNeZero hs true _
    obtain ⟨-, -, hsteps, -⟩ := hist true
    let := (D.steps true i).order
    obtain ⟨hprop, hsm, hstep, -, hb, -⟩ := hsteps i
    have hR : 3 ≤ (s.grid hs true i).coarse := (hleg i).1
    have hfine : CutoffGuards (R := (s.grid hs true i).fine) (n := s.n) r.t :=
      (hlevel true i.castSucc).1
    have hN := noise_obs hprop hstep hfine (show 0 < s.n by omega) (D.b i.val)
      ((D.laws true).U i.castSucc)
    have ho : Output (D.steps true i).data (fun z => z.2) :=
      ⟨measurable_snd, fun W z z' hz x hx => hz (Sum.inr x) (by
        change (D.steps true i).data.obsBlock x ∈ W
        rw [hstep.2.1]
        exact hx)⟩
    have hvm : ∀ j : Fin (s.J+1), Measurable (Run.v (s := s) (ref := true) j) := fun j =>
      (measurable_pi_apply j).comp measurable_fst.snd
    obtain ⟨hb1, hb2, hb3⟩ := hbounds i.castSucc hsource
    change b₀ ≤ D.b i.val at hb1
    change B * logarithmic r.Cmove r.Pmove (D.b i.val) ≤ radius at hb2
    change 4 * ⌈logarithmic r.Cmove r.Pmove (D.b i.val)⌉₊ ≤ radius at hb3
    rw [← hb] at hb1 hb2 hb3
    have hdisj' : ∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3*radius))
        (Compact.neighbourhood (A b) (3*radius)) := fun a b hab =>
      disjoint_of_images hs i.succ _ hcoarse (A a) (A b) _ (hdisj a b hab)
    obtain ⟨κ, μ, K, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      many_step hat hsn hR hb1 hprop hsm (homit.2.1 i) hN ho hr hb2 hb3
        (A := A) (fun a => ⟨(hA.1 a).1,
          setDiameter_le_spread hs hleg i.succ diam k htarget (A a) (hA.1 a).2⟩) hdisj'
        E.P (Run.v i.castSucc) (Run.v i.succ)
        ((hvm i.castSucc).prodMk (hvm i.succ)).aemeasurable (forward_law hv E hE i)
    refine ⟨κ, μ, K, h1, h2, h3, h4, h5, h6, fun a v v' hvv => h7 a v v' fun x hx => hvv ?_,
      h8, h9⟩
    have hne : NeZero (s.sideAt true i.succ) := s.levelNeZero hs true i.succ
    refine mem_inputWindow (hs := hs) (.forward i) (A a) x _ i.succ hcoarse ?_
    have e : Cal.ancestor s true i.castSucc i.succ x =
        Cal.ancestor s true i.succ i.succ ((s.grid hs true i).index x) :=
      ancestor_step i (hleg i) i.succ (by simp) x
    rw [hstep.1] at hx
    exact (congrArg (fun y => y ∈ Compact.neighbourhood
      ((A a).image (Cal.ancestor s true i.succ i.succ)) (2*radius)) e).mpr
      (mem_window_self hs i.succ (A a) _ _ hx)
  | append i undo =>
    cases undo with
    | true => exact htr.elim
    | false =>
      have := s.levelNeZero hs true i
      have hcoarse : (Transition.append i false : Transition s).coarse = i := max_self i
      have : NeZero (s.sideAt true (Transition.append i false : Transition s).target) :=
        s.levelNeZero hs true _
      have : NeZero (s.sideAt true (Transition.append i false : Transition s).coarse) :=
        s.levelNeZero hs true _
      have hdisj' : ∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3*radius))
          (Compact.neighbourhood (A b) (3*radius)) := fun a b hab =>
        disjoint_of_images hs i _ hcoarse (A a) (A b) _ (hdisj a b hab)
      obtain ⟨κ, μ, K, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        happ i hsource (fun d => d.2 i) ((measurable_pi_apply i).comp measurable_snd)
          (fun c => (draws_marginals E hE.2.2.2.1 hE.2.2.2.2.2.1 c).1 i) A hA.1 hdisj'
      refine ⟨κ, μ, K, h1, h2, h3, h4, h5, h6, fun a v v' hvv => h7 a v v' fun x hx => hvv ?_,
        h8, h9⟩
      refine mem_inputWindow (hs := hs) (.append i false) (A a) x _ i hcoarse ?_
      exact mem_window_self hs i (A a) x _ hx
  | terminal undo =>
    cases undo with
    | true => exact htr.elim
    | false =>
      have hcoarse : (Transition.terminal false : Transition s).coarse = Fin.last s.J :=
        max_self _
      have : NeZero (s.sideAt true (Transition.terminal false : Transition s).target) :=
        s.levelNeZero hs true _
      have : NeZero (s.sideAt true (Transition.terminal false : Transition s).coarse) :=
        s.levelNeZero hs true _
      have hdisj' : ∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3*radius))
          (Compact.neighbourhood (A b) (3*radius)) := fun a b hab =>
        disjoint_of_images hs (Fin.last s.J) _ hcoarse (A a) (A b) _ (hdisj a b hab)
      obtain ⟨κ, μ, K, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        happ (Fin.last s.J) hsource (fun d => d.1) measurable_fst
          (fun c => (draws_marginals E hE.2.2.2.1 hE.2.2.2.2.2.1 c).2) A hA.1 hdisj'
      refine ⟨κ, μ, K, h1, h2, h3, h4, h5, h6, fun a v v' hvv => h7 a v v' fun x hx => hvv ?_,
        h8, fun a v hvs => ?_⟩
      · refine mem_inputWindow (hs := hs) (.terminal false) (A a) x _ (Fin.last s.J) hcoarse ?_
        exact mem_window_self hs (Fin.last s.J) (A a) x _ hx
      · have hlast : E.appended (Fin.last s.J) = D.terminal true := hE.2.1.1
        refine (h9 a v hvs).trans ?_
        unfold Cal.windowLaw
        rw [← hlast]
        rfl

end SigmaModel
