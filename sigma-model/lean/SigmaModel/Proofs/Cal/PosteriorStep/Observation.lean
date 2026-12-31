module

public import SigmaModel.Statements.Cal.Posterior
public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Proofs.Cal.PosteriorStep.Bounds
public import SigmaModel.Proofs.Cal.ReverseMGF.Windows

/-!
# The observation step of `CalPosteriorStep` (P2:L4672–4699)

The reverse kernel of an observation step is the residual field followed by the histories. Its
agreement uses the residual agreement (`CalResidualAgreement`), its covariance the positive free
density of the pinned fields (`CalPinnedKernel`) and the exterior comparison
(`CalPinnedExterior`). The bounds here are in the strength `b_i` of the fine level.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalPosteriorStep

open Compact Stiff Cal Hist CalReverseMGF

variable {s : Schedule} {hs : s.Valid} {ref : Bool}

/-- A site is its own ancestor on its grid. -/
theorem ancestor_self (hs : s.Valid) (i : Fin (s.J+1)) (x : s.LevelSite ref i) :
    Cal.ancestor s ref i i x = x := by
  have : NeZero (s.sideAt ref i.val) := s.levelNeZero hs ref i
  unfold Cal.ancestor
  simp only [Nat.sub_self, List.range_zero, List.foldl_nil]
  exact Prod.ext (ZMod.natCast_zmod_val (n := s.sideAt ref i.val) x.1)
    (ZMod.natCast_zmod_val (n := s.sideAt ref i.val) x.2)

theorem descendants_self (hs : s.Valid) (i : Fin (s.J+1)) (A : Finset (s.LevelSite ref i)) :
    descendants s hs ref i i A = A := by
  ext x
  simp [descendants, ancestor_self hs]

/-- The descendants of coarse sites one level finer are the sites of their blocks. -/
theorem descendants_step (hs : s.Valid) (i : Fin s.J) (hg : (s.grid hs ref i).Legal)
    (A : Finset (s.grid hs ref i).Y) :
    descendants s hs ref i.castSucc i.succ A = blockSites (s.grid hs ref i) A := by
  have h : ∀ x : s.LevelSite ref i.castSucc,
      Cal.ancestor s ref i.castSucc i.succ x = (s.grid hs ref i).index x := fun x => by
    rw [ancestor_step i hg i.succ (le_of_eq (Fin.val_succ i).symm) x]
    exact ancestor_self hs i.succ _
  have : NeZero (s.sideAt ref i.castSucc) := s.levelNeZero hs ref i.castSucc
  ext x
  refine Iff.trans ?_ mem_blockSites.symm
  have hx : x ∈ descendants s hs ref i.castSucc i.succ A ↔
      Cal.ancestor s ref i.castSucc i.succ x ∈ A := by
    simp [descendants]
    exact Iff.rfl
  rw [hx, h]
  exact Iff.rfl

variable {D : Chain s hs}

/-- The residual field of an observation step, and the reverse kernel through it. -/
structure ResidualFacts (r : Rules) (E : Reference D true) (i : Fin s.J)
    [LinearOrder (s.grid hs true i).TestLabel]
    (d : StepData (s.grid hs true i).X (s.grid hs true i).Y (s.grid hs true i).Y
      (s.grid hs true i).TestLabel s.n) (V : Level s true i.succ) : Prop where
  prob : IsProbabilityMeasure (Cal.residual D r i V)
  chart : ∀ᵐ q ∂Cal.residual D r i V, q ∈ Compact.chart r.t.τ
  admissible : ∀ᵐ q ∂Cal.residual D r i V,
    CalReverseMGF.Admissible ((D.laws true).centres i V) r.t.σ q
  margin : ∀ q : Config (s.grid hs true i).X s.n,
    CalReverseMGF.Admissible ((D.laws true).centres i V) r.t.σ q → q ∈ Compact.chart r.t.τ
  law : E.reverse.steps i V = stepLaw d (Cal.residual D r i V) V

/-- The residual facts hold on the closed support. -/
theorem residualFacts {r : Rules} (hr : r.Valid) {E : Reference D true} (hE : E.Valid r)
    (i : Fin s.J) :
    let := (D.steps true i).order
    ∀ V ∈ levelSupport D r.t true i.succ, ResidualFacts r E i (D.steps true i).data V := by
  intro _ V hV
  have hr' := hr
  unfold Rules.Valid at hr'
  obtain ⟨hn, -, -, -, htv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hCmove, hcDrop, hcPath, -⟩ := hr'
  have htv' := htv
  unfold Tests.Valid at htv'
  obtain ⟨-, -, -, -, hτ, -, -, -, -, -, hσ, -⟩ := htv'
  have hCh := hE.1
  have hsn : s.n = r.n := hCh.1
  have heqs := hCh.2.2.2.2.2.2.1
  have hobs := hCh.2.2.2.2.2.2.2.2.1
  have hguard := hCh.2.2.2.2.2.2.2.2.2.2.2.1
  have hn3 : 3 ≤ s.n := by rw [hsn]; exact hn
  have hstep := (heqs true).2.2.1 i
  have hprop := hstep.1
  have hsmooth := hstep.2.1
  have hobsstep := hstep.2.2.1
  have hZstep : (D.laws true).Zstep i = (D.steps true i).data.Z ∅ := hstep.2.2.2.2.2
  have hR : 3 ≤ (s.grid hs true i).coarse := (hobs true i).1.1
  have hVchart : V ∈ Compact.chart r.t.τ :=
    levelSupport_subset_chart i.succ (hguard true i.succ).1 hV
  have hchartd : (D.steps true i).data.chart = {r' | r'.1 ∈ Compact.chart r.t.τ} :=
    hobsstep.2.2.2.1
  have norm := HistoryNormalisation.proof s.n hn3 r.Cmove r.Pmove r.cDrop r.cPath hCmove
    hcDrop hcPath (s.grid hs true i).coarse hR _ _ _ (D.steps true i).data hprop hsmooth ∅
    MeasurableSet.empty
  have hfac := (((heqs true).1).2.2 i V hVchart).1
  have hZ0 : ∀ q ∈ Compact.chart r.t.τ, 0 ≤ (D.laws true).Zstep i (q, V) := fun q hq => by
    rw [hZstep]
    have hqV : (q, V) ∈ (D.steps true i).data.chart := by rw [hchartd]; exact hq
    exact zero_le_one.trans (norm.2.2.2.2.2 _ hqV).2.1
  obtain ⟨hp, hch, hadm⟩ := residual_facts (r := r) i V hfac hZ0 hσ
  refine ⟨hp, hch, hadm, fun q hq e => ?_, ?_⟩
  · have h := (hobsstep.2.2.2.2.2.2.2.2.2.2.2.1 V hVchart q hq).1
    exact (h e).trans_le (by linarith)
  · rw [hE.2.2.2.2.1.2.1 i V hV]
    unfold stepLaw Cal.residual Grid.reverseJoint
    rw [hZstep]
    rfl

/-- The covariance of the residual field from the pinned kernels and the exterior comparison. -/
theorem residual_cov_bound {r : Rules} (hσ : 0 < r.t.σ) (i : Fin s.J) (V : Level s true i.succ)
    (hV : V ∈ levelSupport D r.t true i.succ)
    [IsProbabilityMeasure (Cal.residual D r i V)]
    (hadm : ∀ᵐ q ∂Cal.residual D r i V,
      CalReverseMGF.Admissible ((D.laws true).centres i V) r.t.σ q)
    (ker : ∀ B : Finset (s.grid hs true i).Y,
      ∃ K : Kernel (Level s true i.succ × Config (fixedSites (s.grid hs true i) B) s.n)
          (Level s true i.castSucc),
        IsMarkovKernel K ∧
        ∀ V ∈ levelSupport D r.t true i.succ,
          (∀ a : Config (fixedSites (s.grid hs true i) B) s.n,
            pinnedAdmissible B r.t ((D.laws true).centres i) V a →
            let w := pinnedWeight B r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
              ((D.laws true).centres i) ((D.laws true).Zstep i) V a
            Integrable w (productUnif (freeSites (s.grid hs true i) B) s.n) ∧
            0 < ∫ u, w u ∂productUnif (freeSites (s.grid hs true i) B) s.n ∧
            K (V,a) = Cal.pinned D r i B V a) ∧
          let read := fun q : Level s true i.castSucc =>
            fun x : fixedSites (s.grid hs true i) B => q x.val
          (Cal.residual D r i V).map (fun q => (read q,q)) =
            ((Cal.residual D r i V).map read) ⊗ₘ (K.comap (fun a => (V,a)) (by fun_prop)))
    {M c : ℝ}
    (ext : ∀ (A B : Finset (s.grid hs true i).Y) (radius : ℕ), A.Nonempty →
      Compact.neighbourhood A radius ⊆ B →
      ∀ (a a' : Config (fixedSites (s.grid hs true i) B) s.n),
      pinnedAdmissible B r.t ((D.laws true).centres i) V a →
      pinnedAdmissible B r.t ((D.laws true).centres i) V a' →
      let read := fun q : Level s true i.castSucc =>
        fun x : freeSites (s.grid hs true i) A => q x.val
      (SigmaModel.Bg.tv ((Cal.pinned D r i B V a).map read)
        ((Cal.pinned D r i B V a').map read)).toReal ≤ M*A.card*Real.exp (-c*radius))
    (A B : Finset (s.grid hs true i).Y) (hA : A.Nonempty) (l : ℕ)
    (hl : 3*l < Hist.setDistance A B)
    (F G : Config (s.grid hs true i).X s.n → ℝ) (hF : Measurable F) (hF1 : ∀ q, |F q| ≤ 1)
    (hG : Measurable G) (hG1 : ∀ q, |G q| ≤ 1)
    (hFl : ∀ q q', (∀ x, (s.grid hs true i).index x ∈ Compact.neighbourhood A l → q x = q' x) →
      F q = F q')
    (hGl : ∀ q q', (∀ x, (s.grid hs true i).index x ∈ Compact.neighbourhood B l → q x = q' x) →
      G q = G q') :
    let res : Measure (Config (s.grid hs true i).X s.n) := Cal.residual D r i V
    |(∫ q, F q * G q ∂res) - (∫ q, F q ∂res) * ∫ q, G q ∂res| ≤
      2*M * (Compact.neighbourhood A l).card * Real.exp (-c*l) := by
  intro res
  have : IsProbabilityMeasure res :=
    inferInstanceAs (IsProbabilityMeasure (Cal.residual D r i V))
  set Bf := Compact.neighbourhood (Compact.neighbourhood A l) l with hBf
  obtain ⟨K, hKm, hK⟩ := ker Bf
  have hKV := hK V hV
  set KV : Kernel (Config (fixedSites (s.grid hs true i) Bf) s.n)
    (Config (s.grid hs true i).X s.n) := K.comap (fun a => (V, a)) measurable_prodMk_left with hKV'
  have : IsMarkovKernel KV := ⟨fun a => hKm.isProbabilityMeasure (V, a)⟩
  have hA' : (Compact.neighbourhood A l).Nonempty := hA.mono (subset_nbhd _ _)
  have hpin : ∀ a, AdmissibleAt Bf ((D.laws true).centres i V) r.t.σ a →
      KV a = Cal.pinned D r i Bf V a := fun a ha => (hKV.1 a ha).2.2
  have htv : ∀ a a', AdmissibleAt Bf ((D.laws true).centres i V) r.t.σ a →
      AdmissibleAt Bf ((D.laws true).centres i V) r.t.σ a' →
      (SigmaModel.Bg.tv ((KV a).map fun q => fun x : freeSites (s.grid hs true i)
          (Compact.neighbourhood A l) => q x.val)
        ((KV a').map fun q => fun x : freeSites (s.grid hs true i)
          (Compact.neighbourhood A l) => q x.val)).toReal ≤
        M * (Compact.neighbourhood A l).card * Real.exp (-c*l) := by
    intro a a' ha ha'
    rw [hpin a ha, hpin a' ha']
    exact ext (Compact.neighbourhood A l) Bf l hA' Finset.Subset.rfl a a' ha ha'
  have hfar : ∀ y ∈ Compact.neighbourhood B l, y ∉ Bf := notMem_nbhd_of_far A B l hl
  have hsupport : ∀ a, AdmissibleAt Bf ((D.laws true).centres i V) r.t.σ a →
      ∀ᵐ q ∂KV a, fixedRead Bf q = a := fun a ha => by
    rw [hpin a ha]
    exact (pinned_support Bf _ _ _ _ _ _ V a ha hσ).mono fun _ h => h.1
  have h := abs_residual_cov_le res ((D.laws true).centres i V) r.t.σ hadm Bf KV hKV.2 hsupport
    (Compact.neighbourhood A l) (Compact.neighbourhood B l) hfar htv F G hF hF1 hG hG1 hFl hGl
  exact h.trans_eq (by ring)

end SigmaModel.CalPosteriorStep
