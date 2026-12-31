module

public import SigmaModel.Statements.Cal.Bonds
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Lp
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Fail
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Descent
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Chords
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Numerics
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Strength
import SigmaModel.Proofs.Tilt.DescentRuns.Main
import SigmaModel.Proofs.Tilt.MeansStep

/-!
# The bonds, the noise and the failure patches of one cutoff

Support for `TiltProjectedCoupling` (P2:L5636–5643): the three inputs of the telescoping
estimate which do not involve the coupling of level `i`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal NNReal

namespace SigmaModel.TiltProjectedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

/-- The bond bounds of `CalBonds` as moments of the parent-child chords of any restarted law. -/
theorem bond_moments (hE : E.Valid r) (hCL : 0 < r.CL) (hH : 1 ≤ s.H)
    {p Cb : ℝ} (hCb : 0 < Cb) {i : Fin (s.J+1)} {t : Fin (s.J+1)}
    (hhalf : ∀ l : Fin s.J, l.succ ≤ t → s.J - i.val ≤ 2*(s.J - l.succ.val))
    (hB : ∀ (w : Fin (s.J+1)) (ν : Measure (Cal.Level s true w)),
      Cal.Supported ν (Cal.levelSupport D r.t true w) →
      let μ := E.restart w ν
      (∀ i : Fin (s.J+1), i ≤ w →
        Cal.bondLp true i hs μ p.toNNReal ≤ Cb*spinNoise (D.b i.val) +
          (1/2 : ℝ)^(w.val-i.val)*Cal.bondLp true w hs μ p.toNNReal) ∧
      ∀ i : Fin s.J, i.succ ≤ w →
        let g := s.grid hs true i
        Cal.fieldLpLe μ p.toNNReal (fun z (x : g.X) =>
          (z.v i.castSucc x : Amb s.n) - (z.v i.succ (g.index x) : Amb s.n))
          (Cb*(spinNoise (D.b (i.val+1 : ℕ)) + Cal.bondLp true i.succ hs μ p.toNNReal)))
    (μ : Measure (Cal.Level s true (Fin.last s.J)))
    (hμ : Cal.Supported μ (Cal.levelSupport D r.t true (Fin.last s.J)))
    (l : Fin s.J) (hlt : l.succ ≤ t) (x : (s.grid hs true l).X) :
    Lpb (E.restart (Fin.last s.J) μ) p (fun z => ‖(z.v l.castSucc x : Amb s.n) -
        (z.v l.succ ((s.grid hs true l).index x) : Amb s.n)‖)
      (Cb*(1 + Cb + 2*Real.sqrt (r.CL * s.H))*(2*r.CL) * spinNoise (D.b i.val)) := by
  have hCI := hE.1
  have : IsProbabilityMeasure (E.restart (Fin.last s.J) μ) := by
    have : IsProbabilityMeasure μ := hμ.1
    have : IsMarkovKernel (E.givenV (Fin.last s.J)) := hE.2.2.2.1.2.2.2.2.2.2.1 _
    unfold Cal.Reference.restart
    infer_instance
  obtain ⟨h1, h2⟩ := hB (Fin.last s.J) μ hμ
  have hlJ : l.succ.val ≤ s.J := Nat.lt_succ_iff.mp l.succ.isLt
  refine restart_chord (Fin.last s.J) _ p Cb hCb l (h1 l.succ (Fin.le_last _))
    (h2 l (Fin.le_last _)) (Real.sqrt (r.CL * s.H)) (spinNoise (D.b l.succ.val))
    (spinNoise (D.b i.val)) (2*r.CL) ?_ (Real.sqrt_nonneg _) rfl
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_ x
  · rw [Fin.val_last]
    exact half_pow_le hCI hCL hH hlJ
  · exact noise_le hCI hCL hH hlJ (Nat.lt_succ_iff.mp i.isLt) (hhalf l hlt)

/-- The noise moment of every step of the descent. -/
theorem noise_bound (hE : E.Valid r) (hCL : 0 < r.CL) (hH : 1 ≤ s.H)
    {q Cn Hn K : ℝ} (hq : 1 ≤ q) (hHn : Hn ≤ s.H) (hK : max Cn 1 * (2*r.CL) ≤ K)
    (hN : ∀ g : Grid, g.Legal → ∀ B ≥ Hn, ∀ v : Config g.X s.n,
      (∀ y, 1/2 ≤ ‖g.mean r.φ v y‖) →
      let μ := g.noiseLaw r.φ r.t B v
      IsProbabilityMeasure μ ∧
      ∀ y, Integrable (fun w => g.noiseChord r.φ v w y ^ q) μ ∧
        (∫ w, g.noiseChord r.φ v w y ^ q ∂μ) ≤ Cn * B ^ (-q/2))
    {i : Fin (s.J+1)} (l : Fin s.J) (hhalf : s.J - i.val ≤ 2*(s.J - l.val)) :
    ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
      IsProbabilityMeasure ((s.grid hs true l).noiseLaw r.φ r.t (D.b l.val) v) ∧
      ∀ y, ∫⁻ w, ENNReal.ofReal ((s.grid hs true l).noiseChord r.φ v w y) ^ q
        ∂(s.grid hs true l).noiseLaw r.φ r.t (D.b l.val) v ≤
          ENNReal.ofReal (K * spinNoise (D.b i.val)) ^ q := by
  intro v hv
  have hCI := hE.1
  have hlJ : l.val ≤ s.J := l.isLt.le
  have hbl : s.H ≤ D.b l.val := (clock_bounds hCI hlJ).1
  obtain ⟨hp, h⟩ := hN (s.grid hs true l) (hCI.2.2.2.2.2.2.2.2.1 true l).1 (D.b l.val)
    (hHn.trans hbl) v (fun y => Tilt.StepAsm.half_le_mean r hCI l v hv y)
  refine ⟨hp, fun y => lintegral_moment_le (fun _ => norm_nonneg _) hq
    (lt_of_lt_of_le (by linarith) hbl) (h y).1 (h y).2 ?_⟩
  have h1 := noise_le hCI hCL hH hlJ (Nat.lt_succ_iff.mp i.isLt) hhalf
  have h0 : (0:ℝ) ≤ max Cn 1 := zero_le_one.trans (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_left h1 h0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hK (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- The failure patches of one step, summed over the anchors. -/
theorem bad_bound (hr : r.Valid) (hE : E.Valid r) (hCL : 0 < r.CL) (hH : 1 ≤ s.H)
    (hsL : 0 < s.L) {C' : ℝ} {P' : ℕ} (hC' : 1 ≤ C')
    (hExc : TiltLargeComponents.CountBounds r C' P')
    {Pm : Measure (RecordedRun D)} (hPm : IsRecorded r E Pm)
    {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ}
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    {i t : Fin (s.J+1)} (hit : i ≤ t) {T : Measure (Cal.Run s true)} [IsProbabilityMeasure T]
    (hT : T ≪ E.P)
    {G : Finset (s.LevelSite true (Fin.last s.J))}
    {π : G → Measure (Cal.Run s true × Cal.Run s true)}
    (hπ : ∀ x, Bg.IsCoupling (E.Uk i T) E.P (π x))
    {Q : G → Measure (DescentSample D)} [∀ x, IsProbabilityMeasure (Q x)]
    (hQ : ∀ x, IsDescent D i t κ ((π x).map (Prod.map (Cal.Run.v i) (Cal.Run.v i))) (Q x))
    {c : ℝ}
    (hfail : ∀ (A : Type) [Fintype A] [DecidableEq A], 0 < Fintype.card A →
      ∀ (prescr : A → ∀ l : {l : Fin s.J // i ≤ l.castSucc},
          Finset (s.grid hs true l.val).TestLabel)
        (N : {l : Fin s.J // i ≤ l.castSucc} → ℕ) (d : ℕ),
        (∀ x l, (prescr x l).card = N l) →
        (∀ x, (Finset.univ.filter fun y : A =>
          x ≠ y ∧ ∃ l, (prescr x l ∩ prescr y l).Nonempty).card ≤ d) →
      ∀ ρ : A → Measure (RecordsFrom D i × RecordsFrom D i),
        (∀ x, Bg.IsCoupling ((recordedLift E Pm i T).map (recordsFrom D i))
          (Pm.map (recordsFrom D i)) (ρ x)) →
        (∑ x, (ρ x).real {z | ∀ l, prescr x l ⊆
            recordFailures D l.val (z.1 l) ∪ recordFailures D l.val (z.2 l)}) /
            Fintype.card A ≤
          Real.exp (-c * ∑ l, D.b l.val.val*N l) +
            2^(∑ l, N l)*Real.sqrt ((1+(d : ℝ))*(klDiv T E.P).toReal / Fintype.card A))
    {p K1 K g₀ B : ℝ} (hp : 1 ≤ p) (hK1 : 0 ≤ K1) (hg₀ : 0 ≤ g₀)
    (hgg : g₀ ≤ spinNoise (D.b i.val)) (hK : (K1+1) * (2*r.CL)^3 ≤ K)
    (hcount : ∀ b : ℝ, 1 ≤ b →
      ((2*(Nat.ceil (C'*(1+Real.log b)^P'))^2 : ℕ) : ℝ) * Real.exp (-c * b) ≤
        K1 * ((Real.sqrt b)⁻¹) ^ (3*p))
    (hBk : ∀ l : Fin s.J, i ≤ l.castSucc → D.b l.val ≤ B) (Mmax : ℕ)
    (hM : Mmax = Nat.ceil (C'*(1+Real.log (max 1 B))^P'))
    (hkl : (klDiv T E.P).toReal ≤
      (g₀^(3*p)/(4*((Mmax:ℝ)+1)^2))^2/(1+(((4*Mmax+1)^2 : ℕ) : ℝ)) * G.card)
    (l : Fin s.J) (hil : i ≤ l.castSucc) (hlt : l.succ ≤ t)
    (hhalf : s.J - i.val ≤ 2*(s.J - l.val)) (a : Site 0 0) :
    ∑ x : G, Q x {ω | inPatch D l (ω.2 l) (placed s.L (s.J - l.succ.val) x.val a)} ≤
      (Fintype.card G : ℝ≥0∞) *
        ENNReal.ofReal (K * spinNoise (D.b i.val)^3) ^ p := by
  have hCI := hE.1
  have hPP : IsProbabilityMeasure Pm := hPm.1
  have hex := fun x : G => by
    obtain ⟨hrun, hfirst, hsecond, hlaws⟩ :=
      TiltDescentRuns.proof r hr s hs D E hE Pm hPm C P Cs κ hκ i i t le_rfl hit
    exact TiltLargeComponents.exists_record_coupling E Pm i i t le_rfl T (Q x) hrun hfirst
      hsecond (hlaws T hT _ (coupling_fields (hπ x)) (Q x) (hQ x)).1
      (hlaws T hT _ (coupling_fields (hπ x)) (Q x) (hQ x)).2
  choose ρ hρ hev using hex
  obtain ⟨g, hg⟩ : ∃ g, g = spinNoise (D.b i.val) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hlJ : l.val ≤ s.J := l.isLt.le
  have hbl1 : 1 ≤ D.b l.val := hH.trans (clock_bounds hCI hlJ).1
  have hMl : Nat.ceil (C'*(1+Real.log (D.b l.val))^P') ≤ Mmax := by
    rw [hM]
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _)
      (zero_le_one.trans hC'))
    · have := Real.log_nonneg hbl1
      linarith
    · exact add_le_add le_rfl (Real.log_le_log (by linarith)
        ((hBk l hil).trans (le_max_right _ _)))
  obtain ⟨εf, hεf⟩ : ∃ εf : ℝ, εf =
      (g₀^(3*p)/(4*((Mmax:ℝ)+1)^2))^2/(1+(((4*Mmax+1)^2 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hεf0 : 0 ≤ εf := by
    rw [hεf]
    positivity
  rw [← hεf] at hkl
  have hsum := sum_inPatch_le hCI hExc hsL l Mmax hMl a G Q c εf (klDiv T E.P).toReal i hil ρ
    (fun A _ _ hA prescr N d f hN hd _ => hfail A hA prescr N d hN hd (fun y => ρ (f y))
      (fun y => hρ (f y)))
    (fun x B => hev x l hil hlt B) ENNReal.toReal_nonneg hεf0 hkl
  refine hsum.trans ?_
  rw [← hg]
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = Nat.ceil (C'*(1+Real.log (D.b l.val))^P') := ⟨_, rfl⟩
  rw [← hMdef]
  have hMR : (M:ℝ) ≤ (Mmax:ℝ) := by exact_mod_cast hMdef ▸ hMl
  have hnum : ((2*M^2 : ℕ) : ℝ) * (Real.exp (-c * D.b l.val) +
      2 * Real.sqrt ((1+(((4*Mmax+1)^2 : ℕ) : ℝ))*εf)) ≤ (K * g^3)^p := by
    rw [mul_add]
    have hsl : 0 ≤ spinNoise (D.b l.val) := inv_nonneg.mpr (Real.sqrt_nonneg _)
    refine bad_numeric (K1 := K1) (S := 2*r.CL) (g₀ := g₀) (s := spinNoise (D.b l.val)) hK1
      ?_ hg0 hg₀ (hg ▸ hgg) hp hK hsl
      (hg ▸ noise_le hCI hCL hH hlJ (Nat.lt_succ_iff.mp i.isLt) hhalf)
      (hMdef ▸ hcount _ hbl1) ?_
    · have := one_le_CL hCI hCL hH
      linarith
    · rw [hεf]
      push_cast
      exact fail_tolerance (Nat.cast_nonneg M) hMR (Real.rpow_nonneg hg₀ _) (by positivity)
  have hB0 : 0 ≤ K * g^3 := by
    have h1 : 0 ≤ K := le_trans (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) hK
    exact mul_nonneg h1 (pow_nonneg hg0 _)
  have hcard : (Fintype.card G : ℝ≥0∞) = ENNReal.ofReal (G.card : ℝ) := by
    rw [Fintype.card_coe, ENNReal.ofReal_natCast]
  rw [hcard, ENNReal.ofReal_rpow_of_nonneg hB0 (by linarith),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hnum
    (Nat.cast_nonneg G.card)))
  ring

end SigmaModel.TiltProjectedCoupling
