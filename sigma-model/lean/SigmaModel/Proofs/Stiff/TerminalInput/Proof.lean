module

public import SigmaModel.Statements.Stiff.HistoryInput
import SigmaModel.Proofs.Stiff.TerminalInput.EmptyObservation
import SigmaModel.Proofs.Stiff.TerminalInput.Increment
import SigmaModel.Proofs.Stiff.TerminalInput.Penalty
import SigmaModel.Proofs.Stiff.TerminalInput.Quadratic
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Compact.Truncation.Smoothness
import SigmaModel.Proofs.Moves.EndCounts.EnergySum

/-!
# TerminalHistoryInput (P2:L2459–2463, L4573–4582)

Terminal history blocks are sites. The remainder, quadratic and bond penalty
give the jet estimates. Same-grid increments retain the given margin.
-/

public section

namespace SigmaModel.TerminalHistoryInput

open Compact Hist SigmaModel.Pred CompactLocalCentres

section

variable {R n : ℕ} [NeZero R] [LinearOrder (Bond R)]
  {d : StepData (Site R R) Empty (Site R R) (Bond R) n}
  {t : Tests} {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
  {a₂ : ℝ} {cut : PassProfile 1 2}

omit [NeZero R] [LinearOrder (Bond R)] in
private theorem admissible_order {m : ℕ} {I : Fin m → Site R R ⊕ Empty}
    (h : admissibleJet I) : m ≤ 8 := by
  rcases h with ⟨hm, h | ⟨_, hobs⟩⟩
  · exact h
  · have ho := hobs ⟨0, hm⟩
    cases hi : I ⟨0, hm⟩ with
    | inl x => simp [hi] at ho
    | inr y => exact y.elim

private theorem fine_block (h : TerminalStep d t U a₂ cut) (x : Site R R) :
    d.blockOf (Sum.inl x) = x := congrFun h.1 x

private theorem chart_spin (h : TerminalStep d t U a₂ cut) {r} (hr : r ∈ d.chart) :
    r.1 ∈ chart t.τ := by
  rwa [h.2.2.1] at hr

private theorem spin_agree (h : TerminalStep d t U a₂ cut) {A} {r r'}
    (ha : d.Agree A r r') : ∀ x ∈ A, r.1 x = r'.1 x :=
  fun x hx => ha (Sum.inl x) (by rwa [fine_block h])

private theorem terminal_jet (h : TerminalStep d t U a₂ cut)
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart t.τ)))
    (hV : ContDiffOn ℝ (↑(⊤ : ENat))
      (normalizedExtension (t.V : Config (Site R R) n → ℝ)) (ambientChart (chart t.τ)))
    {r : State (Site R R) Empty n} (hr : r ∈ d.chart) {m : ℕ}
    (I : Fin m → Site R R ⊕ Empty) (v : Fin m → Amb n) :
    jointJet d.energy r I v =
      jet (remainder K U) r.1 (d.blockOf ∘ I) v +
        jet (spinQuadratic K) r.1 (d.blockOf ∘ I) v +
        jet t.V r.1 (d.blockOf ∘ I) v := by
  have hI : Sum.inl ∘ (d.blockOf ∘ I) = I := by
    funext j
    cases hi : I j with
    | inl x => simp only [Function.comp_apply, hi, fine_block h]
    | inr e => exact e.elim
  have hchart : IsOpen (chart (R := R) (n := n) t.τ) := isOpen_chart _
  have hr' := chart_spin h hr
  have hVsum : ContDiffOn ℝ (↑(⊤ : ENat))
      (normalizedExtension (spinEnergy t U)) (ambientChart (chart t.τ)) := by
    change ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension (fun q => U q + t.V q))
      (ambientChart (chart t.τ))
    rw [normalizedExtension_fun_add]
    exact hU.add hV
  have eqEnergy (r : State (Site R R) Empty n) (hr : r.1 ∈ chart t.τ) :
      d.energy r = spinEnergy t U r.1 := h.2.2.2.2.2.1 r (by rwa [h.2.2.1])
  have hjet := jointJet_empty_eq hchart hVsum eqEnergy hr' (d.blockOf ∘ I) v
  rw [hI] at hjet
  rw [hjet]
  change jet (fun q => U q + t.V q) r.1 _ _ = _
  rw [jet_fun_add hchart (hU.of_le (by simp)) (hV.of_le (by simp)) hr']
  have hQ := CompactQuartic.quadratic_smooth (τ := t.τ) (n := n) K
  have hrem : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension (remainder K U))
      (ambientChart (chart t.τ)) := by
    rw [CompactQuartic.remainder_extension]
    exact hU.sub hQ
  have hsplit : (fun q => remainder K U q + spinQuadratic K q) = U :=
    funext fun q => sub_add_cancel (U q) (spinQuadratic K q)
  rw [← jet_fun_add hchart (hrem.of_le (by simp)) (hQ.of_le (by simp)) hr', hsplit]

end

private theorem exp_le_of_rate {a a' : ℝ} (ha : a ≤ a') (s : ℕ) :
    Real.exp (-a' * s) ≤ Real.exp (-a * s) := by
  apply Real.exp_le_exp.mpr
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  nlinarith

private theorem jet_budget {A a a' B : ℝ} (hA : 0 ≤ A) (ha : a ≤ a') (hB : 1 ≤ B)
    (s : ℕ) : A * Real.exp (-a' * s) ≤ A * B * Real.exp (-a * s) :=
  mul_le_mul (le_mul_of_one_le_right hA hB) (exp_le_of_rate ha s)
    (Real.exp_nonneg _) (mul_nonneg hA (zero_le_one.trans hB))

end SigmaModel.TerminalHistoryInput

namespace SigmaModel

open Compact Hist SigmaModel.Pred TerminalHistoryInput

theorem TerminalHistoryInput.proof : TerminalHistoryInput.Stmt := by
  intro n hn cK csp η B _ hcsp hη hB t ht M M' p hM' _ s₀
  let a := min 1 (min csp η) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hac : a ≤ csp := by
    have h := (min_le_right (1 : ℝ) (min csp η)).trans (min_le_left csp η)
    dsimp [a]
    linarith
  have haη : a ≤ η := by
    have h := (min_le_right (1 : ℝ) (min csp η)).trans (min_le_right csp η)
    dsimp [a]
    linarith
  obtain ⟨Aq, hAq, qEst⟩ := quadraticJetEstimates n 8 hcsp hB
  have htζ : 0 ≤ t.ζ := ht.2.2.1.le
  have htδ : 0 < t.δ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hδ, _⟩ := ht
    exact hδ
  obtain ⟨Av, hAv, vEst⟩ := penaltyJetEstimates n 8 t htδ htζ ha.le
  obtain ⟨Ai, hAi, iEst⟩ := penaltyIncrementEstimate (n := n) t htζ a
  let D := 1 + M' + ∑ m ∈ Finset.range 9, |M m|
  have hsum : 0 ≤ ∑ m ∈ Finset.range 9, |M m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hDM : M' ≤ D := by dsimp [D]; linarith
  have hcoeff (m : ℕ) (hm : m ≤ 8) : M m ≤ D := by
    have h := Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : m < 9))
    dsimp [D]
    linarith [le_abs_self (M m)]
  let C := D + Aq + Av + Ai + 1
  let P := ⌈p⌉₊
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, P, hC, ?_⟩
  intro R _ _ hR d U K a₂ cut hb hterm hreg hK hinc
  have hbP : 1 ≤ d.b ^ P := one_le_pow₀ hb
  have hbp : d.b ^ p ≤ d.b ^ P := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil p)
  have hV : ContDiffOn ℝ (↑(⊤ : ENat))
      (normalizedExtension (t.V : Config (Site R R) n → ℝ)) (ambientChart (chart t.τ)) :=
    ((CompactTestSmoothness.proof t ht).2 R n hR hn).1.mono fun w hw => ⟨hw.1, Set.mem_univ _⟩
  have hJ {r} (hr : r ∈ d.chart) {m : ℕ} (I : Fin m → Site R R ⊕ Empty) v :=
    terminal_jet (K := K) hterm hreg.1 hV hr I v
  obtain ⟨qBound, qAgree⟩ := qEst R K hK
  obtain ⟨vBound, vAgree⟩ := vEst R
  constructor
  · intro r hr m I v hI hv
    let J := d.blockOf ∘ I
    have hm := admissible_order hI
    have hrem := (hreg.2.2.2 m hI.1 hm J v hv r.1 (chart_spin hterm hr)).1
    rw [hJ hr I v]
    have h₁ := hrem.trans
      ((mul_le_mul_of_nonneg_right (hcoeff _ (by omega)) (Real.exp_nonneg _)).trans
        (jet_budget (zero_le_one.trans hD) hac hbP (diameter J)))
    have h₂ := (qBound r.1 m hI.1 hm J v hv).trans (jet_budget hAq.le hac hbP (diameter J))
    have h₃ := (vBound r.1 m hI.1 hm J v hv).trans (jet_budget hAv le_rfl hbP (diameter J))
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
      |>.trans ?_)
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
    gcongr
    dsimp [C]
    linarith
  · intro r hr r' hr' m I v hI hv j l _ hagree
    let J := d.blockOf ∘ I
    have hm := admissible_order hI
    have hs : ∀ x, siteDist x (J j) ≤ l → r.1 x = r'.1 x := fun x hx =>
      spin_agree hterm hagree x
        (CompactQuartic.ball_contains_dist _ _ _ ((Bg.PathGeometry.dist_comm _ _).trans_le hx))
    have hbnd : (if m < 8 then M' else d.b ^ p) ≤ D * d.b ^ P := by
      split_ifs
      · exact hDM.trans (le_mul_of_one_le_right (zero_le_one.trans hD) hbP)
      · exact hbp.trans (le_mul_of_one_le_left (zero_le_one.trans hbP) hD)
    have hrem := (hreg.2.2.2 m hI.1 hm J v hv r.1 (chart_spin hterm hr)).2
      r'.1 (chart_spin hterm hr') j l hs
    have h₁ := hrem.trans (mul_le_mul (exp_le_of_rate hac l) hbnd
      (by split_ifs <;> positivity) (Real.exp_nonneg _))
    have h₂ := (qAgree r.1 r'.1 m hm J v hv j l hs).trans (jet_budget hAq.le hac hbP l)
    have h₃ := (vAgree r.1 r'.1 m hm J v hv j l hs).trans (jet_budget hAv le_rfl hbP l)
    rw [hJ hr I v, hJ hr' I v, add_sub_add_comm, add_sub_add_comm]
    rw [mul_comm (Real.exp (-a * l))] at h₁
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
      |>.trans ?_)
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
    gcongr
    dsimp [C]
    linarith
  · intro A s hs r₀ hr₀ r₁ hr₁ v₀ hv₀ v₁ hv₁ hq hv h₀ h₁
    have hq' : ∀ x ∉ A, r₀.1 x = r₁.1 x := fun x hx =>
      spin_agree hterm hq x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
    have hv' : ∀ x ∉ A, v₀.1 x = v₁.1 x := fun x hx =>
      spin_agree hterm hv x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
    have hUinc := incrementMatch_identity hinc A hs
      (chart_spin hterm hr₀) (chart_spin hterm hr₁) (chart_spin hterm hv₀) (chart_spin hterm hv₁)
      hq' hv' (spin_agree hterm h₀) (spin_agree hterm h₁)
    have hVinc := iEst R hR A s r₀.1 r₁.1 v₀.1 v₁.1 hq' hv'
      (spin_agree hterm h₀) (spin_agree hterm h₁)
    have ee := hterm.2.2.2.2.2.1
    rw [ee r₀ hr₀, ee r₁ hr₁, ee v₀ hv₀, ee v₁ hv₁]
    change |(U r₁.1 + t.V r₁.1 - (U r₀.1 + t.V r₀.1)) -
      (U v₁.1 + t.V v₁.1 - (U v₀.1 + t.V v₀.1))| ≤ _
    simp only [add_sub_add_comm]
    have hu := mul_le_mul_of_nonneg_left (exp_le_of_rate haη s)
      (show 0 ≤ (1 : ℝ) * A.card by positivity)
    refine (abs_add_le _ _).trans ((add_le_add (hUinc.trans hu) hVinc).trans ?_)
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (Real.exp_nonneg _)
    have hh : 1 + Ai ≤ C := by dsimp [C]; linarith
    exact hh.trans (le_mul_of_one_le_right hC.le hbP)

end SigmaModel
