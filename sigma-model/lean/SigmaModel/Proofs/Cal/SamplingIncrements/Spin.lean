module

public import SigmaModel.Statements.Cal.Sampling
public import SigmaModel.Defs.Cal.Setup
import SigmaModel.Proofs.Hist.LocalAgreement.Closed.HistoryLogIncrement
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Cal.SamplingIncrements.History
import SigmaModel.Proofs.Cal.SamplingIncrements.Level
import SigmaModel.Proofs.Cal.SamplingIncrements.Change
import SigmaModel.Proofs.Cal.SamplingIncrements.Geometry

/-!
# Increments of the terminal spin energy, for CalSamplingIncrements

P2:L4606. On admissible fields the terminal energy is `W = b (U + V) - log Z`. A change on the
four faces at one vertex changes it by a bounded amount. Changes at the faces of two distant
vertices almost add: the regular part by e.hist.mixed of the appended terminal step, the
logarithm of the history sum by l.hist.local.
-/

public section

namespace SigmaModel.CalSamplingIncrements

open MeasureTheory Compact Stiff Cal Hist

/-- Agreement of spin fields is agreement of the states of a terminal step. -/
private theorem agree_spins {J : Type} [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    {d : StepData (Site R R) Empty (Site R R) J n} (hb : d.block = id)
    {A : Finset (Site R R)} {q q' : Config (Site R R) n} (h : ∀ x ∈ A, q x = q' x) :
    d.Agree A (spinState q) (spinState q') := by
  rintro (x | y) hz
  · have hblock : d.blockOf (.inl x) = x := congrFun hb x
    rw [hblock] at hz
    exact h x hz
  · exact y.elim

/-- The increments of the terminal spin energy, uniform in the chain at a fixed `H` and a fixed
number of levels from the end. P2:L4606. -/
theorem spin_increments (r : Rules) (hr : r.Valid) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k : ℕ,
    ∃ B₁ B₂ c : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < c ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ (ref : Bool) (E : Reference D ref), E.Valid r →
    ∀ i : Fin (s.J+1), depth i = k →
    ∀ [NeZero (s.sideAt ref i / s.mesh)],
    ∃ W : Config (Site (s.sideAt ref i) (s.sideAt ref i)) s.n → ℝ,
      Measurable W ∧
      (∀ q, outputAdmissible (K := s.mesh) r.a₂ q → E.W r.t i q = W q) ∧
      (∀ (z : Site (s.sideAt ref i/s.mesh) (s.sideAt ref i/s.mesh)) q q',
        outputAdmissible (K := s.mesh) r.a₂ q → outputAdmissible (K := s.mesh) r.a₂ q' →
        (∀ x ∉ incident (R := s.sideAt ref i) (K := s.mesh) z, q x = q' x) →
        |W q' - W q| ≤ B₁) ∧
      ∀ z w : Site (s.sideAt ref i/s.mesh) (s.sideAt ref i/s.mesh), r.s₀+20 ≤ siteDist z w →
        ∀ q₀ q₁ q₂ q₃,
        outputAdmissible (K := s.mesh) r.a₂ q₀ → outputAdmissible (K := s.mesh) r.a₂ q₁ →
        outputAdmissible (K := s.mesh) r.a₂ q₂ → outputAdmissible (K := s.mesh) r.a₂ q₃ →
        (∀ x ∉ incident (R := s.sideAt ref i) (K := s.mesh) z, q₀ x = q₁ x) →
        (∀ x ∉ incident (R := s.sideAt ref i) (K := s.mesh) z, q₂ x = q₃ x) →
        (∀ x ∉ incident (R := s.sideAt ref i) (K := s.mesh) w, q₀ x = q₂ x) →
        (∀ x ∉ incident (R := s.sideAt ref i) (K := s.mesh) w, q₁ x = q₃ x) →
        |W q₃ - W q₂ - W q₁ + W q₀| ≤ B₂ * Real.exp (-c * siteDist z w) := by
  have hrules := hr
  obtain ⟨hn, -, -, -, ht, -, -, -, -, -, -, ha₂, hmesh2, -, hCL, -, hη, hα, -, -, -, -,
    -, -, -, -, -, -, -, -, -, hCm, hcD, hcP, -⟩ := hr
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hτ1 : r.t.τ < 1 := ht.2.2.2.2.2.1
  have hζ : 0 ≤ r.t.ζ := ht.2.2.1.le
  obtain ⟨CU, a, hCU, ha, hlevel⟩ := level_energy r hrules
  obtain ⟨_, _, hlog⟩ := HistoryLogIncrement.proof r.α hα
  obtain ⟨BL, cL, bL, hBL, hcL, -, hlog⟩ :=
    hlog r.n hn r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCm hcD hcP
  obtain ⟨Kh, v, bh, hKh, hv, -, hmix⟩ :=
    history_mixed (n := r.n) (P := r.Pmove) (sStar := r.s₀) hn hα hCm hcD hcP
  obtain ⟨MU, hMU, hchange⟩ :=
    energy_change r.n hn hCU ha hη (2*r.t.mesh) r.s₀
  obtain ⟨MV, hMV, hpen⟩ := penalty_change r.t hζ
  obtain ⟨H₁, hH₁, hside⟩ := side_large r hrules (200 * (2*r.t.mesh + r.s₀ + 3))
  refine ⟨max H₁ (max bL bh), hH₁.trans (le_max_left _ _), fun H hH k => ?_⟩
  set N : ℝ := (((4*r.t.mesh+1)^2 : ℕ) : ℝ) with hN
  set bmax : ℝ := r.CL * (H + k) with hbmax
  set c : ℝ := min r.α v with hc
  have hH1 : 1 ≤ H := hH₁.trans ((le_max_left _ _).trans hH)
  have hbmax0 : 0 ≤ bmax := mul_nonneg hCL.le (add_nonneg (by linarith) (Nat.cast_nonneg _))
  have hc0 : 0 < c := lt_min hα hv
  have hCm0 : 0 ≤ r.Cmove := zero_le_one.trans hCm
  refine ⟨bmax * (MU + MV * N) + BL * N,
    (bmax * (r.Cmove * bmax ^ r.Pmove) + Kh) * N * Real.exp (11 * c), c,
    by positivity, by positivity, hc0, ?_⟩
  intro s hs D hsH ref E hE i hdep _
  have hchain := hE.1
  obtain ⟨hsn, -, hsmesh, -, -, -, -, -, -, hClock, -, hGuard, -⟩ := hE.1
  obtain ⟨hP, hSm, -, hStep, hdb, radius, hStage⟩ := hE.2.1.2 i
  rw [← hsn] at hlog hmix hchange
  let := s.levelNeZero hs ref i
  let := (E.appended i).order
  set d := (E.appended i).data with hd
  set U := (D.laws ref).U i with hU
  change RuleProperties d r.Cmove r.Pmove r.cDrop r.cPath at hP
  change RuleSmooth d r.Cmove r.Pmove at hSm
  change TerminalStep d r.t U r.a₂ r.cut at hStep
  change d.b = D.b i.val at hdb
  change StageInputs d r.Cmove r.Pmove r.α r.s₀ radius (decide (4 ≤ s.n)) at hStage
  obtain ⟨hblock, hpaths, hchart, -, -, henergy, -, -⟩ := hStep
  have hi : i.val ≤ s.J := Nat.lt_succ_iff.mp i.isLt
  have hHb : H ≤ d.b := by
    rw [hdb, ← hsH]
    exact hClock.2.2.1 _ hi
  have hbup : d.b ≤ bmax := by
    rw [hdb, hbmax, ← hsH, ← hdep]
    exact (hClock.2.2.2.2.1 _ hi).2.2
  have hb1 : 1 ≤ d.b := hH1.trans hHb
  have hb0 : 0 ≤ d.b := zero_le_one.trans hb1
  have hbL : bL ≤ d.b := ((le_max_left _ _).trans ((le_max_right _ _).trans hH)).trans hHb
  have hbh : bh ≤ d.b := ((le_max_right _ _).trans ((le_max_right _ _).trans hH)).trans hHb
  have hR : 3 ≤ s.sideAt ref i := hs.2.2.2.2.2.2.2.2.1 ref i hi
  have hRlarge : 200 * (2*r.t.mesh + r.s₀ + 3) ≤ s.sideAt ref i :=
    hside s hs D hchain (by rw [hsH]; exact (le_max_left _ _).trans hH) ref i
  have hK : 0 < s.mesh := hs.2.2.2.1
  obtain ⟨hreg, hinc⟩ := hlevel s hs D hchain ref i (hdb ▸ hb1)
  -- admissible fields lie in the small chart
  have small (q : Config (Site (s.sideAt ref i) (s.sideAt ref i)) s.n)
      (hq : outputAdmissible (K := s.mesh) r.a₂ q) : q ∈ chart (r.t.τ/8) := by
    refine ((hGuard ref i).2.2 q fun e => (hq e).trans ?_).2
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    split_ifs <;> linarith
  have inD (q : Config (Site (s.sideAt ref i) (s.sideAt ref i)) s.n)
      (hq : outputAdmissible (K := s.mesh) r.a₂ q) : spinState q ∈ d.chart := by
    rw [hchart]
    exact fun e => (small q hq e).trans (by linarith)
  have hEn (q : Config (Site (s.sideAt ref i) (s.sideAt ref i)) s.n)
      (hq : outputAdmissible (K := s.mesh) r.a₂ q) :
      d.energy (spinState q) = U q + r.t.V q := henergy _ (inD q hq)
  have hcard (z : Site (s.sideAt ref i/s.mesh) (s.sideAt ref i/s.mesh)) :
      ((incident (R := s.sideAt ref i) (K := s.mesh) z).card : ℝ) ≤ N := by
    rw [hN, ← hsmesh]
    exact_mod_cast card_incident_le hK z
  have hspin : Measurable (spinState : Config (Site (s.sideAt ref i) (s.sideAt ref i)) s.n → _) :=
    (continuous_id.prodMk (continuous_pi fun e => e.elim)).measurable
  have hZ : Measurable (d.Z ∅) := by
    obtain ⟨hf, -, hm, -⟩ := HistoryNormalisation.proof s.n (hsn ▸ hn) r.Cmove r.Pmove
      r.cDrop r.cPath hCm hcD hcP _ hR _ _ _ d hP hSm ∅ MeasurableSet.empty
    have := hf
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨fun q => d.b * d.energy (spinState q) - Real.log (d.Z ∅ (spinState q)),
    ((hP.energy.1.comp hspin).const_mul _).sub (hZ.comp hspin).log, ?_, ?_, ?_⟩
  · intro q hq
    change D.b i.val * (U q + r.t.V q) - Real.log (d.Z ∅ (spinState q)) = _
    rw [← hdb, ← hEn q hq]
  · intro z q q' hq hq' hag
    -- the regular energy, the penalty and the logarithm
    have hball : ∀ y ∉ ball (spinSite (s.sideAt ref i) s.mesh z) (2*r.t.mesh), q y = q' y :=
      fun y hy => hag y fun h => hy (hsmesh ▸ incident_subset_ball hK z h)
    have h₁ : |U q' - U q| ≤ MU :=
      hchange _ hRlarge r.t.τ hτ hτ1 U hreg hinc _ q q' (small q hq) (small q' hq') hball
    have h₂ : |r.t.V q' - r.t.V q| ≤ MV * N :=
      (hpen _ _ _ q q' hag).trans (mul_le_mul_of_nonneg_left (hcard z) hMV)
    have h₃ : |Real.log (d.Z ∅ (spinState q')) - Real.log (d.Z ∅ (spinState q))| ≤ BL * N := by
      refine (hlog _ hR _ _ _ d hbL hP hSm hStage.incoming ∅ MeasurableSet.empty _ (inD q hq)
        _ (inD q' hq') _ (agree_spins hblock fun x hx => hag x
          (Finset.mem_sdiff.mp hx).2)).trans ?_
      have he : Real.exp (-cL * d.b) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hcL.le hb0)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hcard z) hBL.le) he (Real.exp_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    have hE₁ : |d.energy (spinState q') - d.energy (spinState q)| ≤ MU + MV * N := by
      rw [hEn q hq, hEn q' hq', add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
    have h₄ : |d.b * (d.energy (spinState q') - d.energy (spinState q))| ≤
        bmax * (MU + MV * N) := by
      rw [abs_mul, abs_of_nonneg hb0]
      exact mul_le_mul hbup hE₁ (abs_nonneg _) hbmax0
    have split : d.b * d.energy (spinState q') - Real.log (d.Z ∅ (spinState q')) -
        (d.b * d.energy (spinState q) - Real.log (d.Z ∅ (spinState q))) =
        d.b * (d.energy (spinState q') - d.energy (spinState q)) -
          (Real.log (d.Z ∅ (spinState q')) - Real.log (d.Z ∅ (spinState q))) := by ring
    rw [split]
    exact (abs_sub _ _).trans (add_le_add h₄ h₃)
  · intro z w hfar q₀ q₁ q₂ q₃ h₀ h₁ h₂ h₃ a₀ a₂' c₀ c₁
    -- the margin in spin sites
    set δ := siteDist z w with hδ
    set l := s.mesh * (δ - 10) - 1 with hl
    have hmesh1 : 2 ≤ s.mesh := hsmesh.symm ▸ hmesh2
    have hprod : 2 * (δ - 10) ≤ s.mesh * (δ - 10) := Nat.mul_le_mul_right _ hmesh1
    have hls : r.s₀ ≤ l := by omega
    have hlδ : δ ≤ l + 11 := by omega
    have near : ∀ x ∈ neighbourhood (incident (R := s.sideAt ref i) (K := s.mesh) z) l,
        x ∉ incident (R := s.sideAt ref i) (K := s.mesh) w := by
      intro x hx hxw
      obtain ⟨y, hy, hyx⟩ := (Finset.mem_filter.mp hx).2
      have h := incident_far hK z w hy hxw
      have e : siteDist y x = siteDist x y := by
        unfold siteDist
        rw [← neg_sub x.1, ← neg_sub x.2, ZMod.natAbs_valMinAbs_neg,
          ZMod.natAbs_valMinAbs_neg]
      rw [e, ← hδ] at h
      have hsplit : s.mesh * δ = s.mesh * (δ - 10) + 10 * s.mesh := by
        rw [mul_comm 10, ← Nat.mul_add]
        congr 1
        omega
      omega
    have hne : (incident (R := s.sideAt ref i) (K := s.mesh) z).Nonempty := by
      refine ⟨spinSite _ _ z, ?_⟩
      have hface : spinSite (s.sideAt ref i) s.mesh z ∈ faceSites z :=
        Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, by simp⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hface))
    have off {q q' : Config (Site (s.sideAt ref i) (s.sideAt ref i)) s.n}
        (h : ∀ x ∉ incident (R := s.sideAt ref i) (K := s.mesh) z, q x = q' x) :
        d.Agree (Finset.univ \ incident (R := s.sideAt ref i) (K := s.mesh) z)
          (spinState q) (spinState q') :=
      agree_spins hblock fun x hx => h x (Finset.mem_sdiff.mp hx).2
    have across {q q' : Config (Site (s.sideAt ref i) (s.sideAt ref i)) s.n}
        (h : ∀ x ∉ incident (R := s.sideAt ref i) (K := s.mesh) w, q x = q' x) :
        d.Agree (neighbourhood (incident (R := s.sideAt ref i) (K := s.mesh) z) l)
          (spinState q) (spinState q') :=
      agree_spins hblock fun x hx => h x (near x hx)
    have hE₂ := hStage.incoming.increment _ l hls _ (inD q₀ h₀) _ (inD q₁ h₁) _ (inD q₂ h₂)
      _ (inD q₃ h₃) (off a₀) (off a₂') (across c₀) (across c₁)
    have hZ₂ := hmix _ hR _ _ _ d hbh hP hSm hStage.incoming
      (fun h => hStage.pathMaps (hpaths ▸ h)) _ l hne _ (inD q₀ h₀) _ (inD q₁ h₁)
      _ (inD q₂ h₂) _ (inD q₃ h₃) (off a₀) (off a₂') (across c₀) (across c₁)
    -- the two rates
    have hdecay (u : ℝ) (hu : c ≤ u) :
        Real.exp (-u * l) ≤ Real.exp (11 * c) * Real.exp (-c * δ) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : (δ : ℝ) ≤ l + 11 := by exact_mod_cast hlδ
      have h2 := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) l)
      have h3 := mul_le_mul_of_nonneg_left h1 hc0.le
      linarith
    have hpow : d.b ^ r.Pmove ≤ bmax ^ r.Pmove := pow_le_pow_left₀ hb0 hbup _
    have hA := hcard z
    set e := Real.exp (11 * c) * Real.exp (-c * δ) with he
    have he0 : 0 ≤ e := by positivity
    have hE₃ : |(d.energy (spinState q₁) - d.energy (spinState q₀)) -
        (d.energy (spinState q₃) - d.energy (spinState q₂))| ≤
        r.Cmove * bmax ^ r.Pmove * N * e := by
      refine hE₂.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow hCm0) hA
        (Nat.cast_nonneg _) (by positivity)) (hdecay _ (min_le_left _ _)) (Real.exp_nonneg _)
        (by positivity))
    have hZ₃ := hZ₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA hKh.le)
      (hdecay v (min_le_right _ _)) (Real.exp_nonneg _) (by positivity))
    have split : d.b * d.energy (spinState q₃) - Real.log (d.Z ∅ (spinState q₃)) -
        (d.b * d.energy (spinState q₂) - Real.log (d.Z ∅ (spinState q₂))) -
        (d.b * d.energy (spinState q₁) - Real.log (d.Z ∅ (spinState q₁))) +
        (d.b * d.energy (spinState q₀) - Real.log (d.Z ∅ (spinState q₀))) =
        -(d.b * ((d.energy (spinState q₁) - d.energy (spinState q₀)) -
            (d.energy (spinState q₃) - d.energy (spinState q₂)))) +
          ((Real.log (d.Z ∅ (spinState q₁)) - Real.log (d.Z ∅ (spinState q₀))) -
            (Real.log (d.Z ∅ (spinState q₃)) - Real.log (d.Z ∅ (spinState q₂)))) := by ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg hb0]
    refine (add_le_add (mul_le_mul hbup hE₃ (abs_nonneg _) hbmax0) hZ₃).trans_eq ?_
    rw [he]
    ring

end SigmaModel.CalSamplingIncrements
