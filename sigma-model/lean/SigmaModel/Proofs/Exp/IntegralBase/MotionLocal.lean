module

public import SigmaModel.Proofs.Exp.IntegralBase.PhysicalLocal
public import SigmaModel.Proofs.Exp.IntegralBase.MotionChart

/-! The moving integrand for SelectionIntegralBase, L1494–L1496 and L1666–L1675. -/

public section

namespace SigmaModel.IntegralBase

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (s : StepState n G G') (C : Finset (StepLabel G G'))

open Classical in
@[expose] noncomputable def heldSites : Finset G :=
  physicalSites X s.B C ∪ X.fixed s.B s.m

open Classical in
theorem move_agree_physical {j : ℕ} (A : Fin j → G' → Skew n) (z : Fin j → ℝ) :
    AgreePhysical X C {s with V := rotateSpins A z s.V}
      (X.moveInput (heldSites X s C) A z s.q) := by
  intro x hx
  simp [StepOn.moveInput,show x ∈ heldSites X s C from hx]

variable (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg)
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hmask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M)
    (hm : s.m = StepOn.patternOf C)
    (hB : ∀ l ∈ C, X.supp l ⊆ s.B)

include hg hc havg hM hR hu hmask hm hB in
theorem marked_movement (act : Finset (EdgeOf G)) (choice : G' → Option Lattice)
    (hchoice : ∀ Y k, choice Y = some k → k ∈ X.g.block)
    {j : ℕ} (A : Fin j → G' → Skew n) (z : Fin j → ℝ) :
    X.marked {s with
        V := rotateSpins A z s.V
        q := X.moveInput (heldSites X s C) A z s.q} act choice =
      X.marked {s with V := rotateSpins A z s.V} act choice := by
  let t := {s with V := rotateSpins A z s.V}
  let q' := X.moveInput (heldSites X s C) A z s.q
  have h : AgreePhysical X C t q' := move_agree_physical X s C A z
  have hs : X.g.side ≤ X.M := by
    exact_mod_cast (show (X.g.side : ℝ) ≤ X.M by
      linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M)])
  exact marked_q_congr X t q' hg hc havg act choice hchoice hR hu hM hmask
    (agree_fixed X C t q' h) (agree_mark X C t q' hg hc hs hm hB h)

include hg hc havg hM hR hu hmask hm hB in
theorem factor_movement
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    {r : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (l : StepLabel G G') (hl : l ∈ C) (hn : ∀ o, l ≠ .chart o)
    {j : ℕ} (A : Fin j → G' → Skew n) (z : Fin j → ℝ) :
    X.factor {s with
        V := rotateSpins A z s.V
        q := X.moveInput (heldSites X s C) A z s.q} l =
      X.factor {s with V := rotateSpins A z s.V} l := by
  let t := {s with V := rotateSpins A z s.V}
  let q' := X.moveInput (heldSites X s C) A z s.q
  have h : AgreePhysical X C t q' := move_agree_physical X s C A z
  exact nonchart_factor_q_congr X C t q' hg hc hm hB h havg hM hR hu hmask hsym hF hK l hl hn

section Bounds

variable (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    {r : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    {D : ℝ} (hcut : CutoffJets X s D)
    {w : TermKind → G' → Finset G' → ℝ} (hw : ∀ κ, X.KindBound r κ (w κ))
    (hno : ¬ hasOutput s.m) (hKc : 0 < X.Kc)

include hg hc havg hM hR hu hmask hm hB hsym hF hK hcut hw hno hKc in
theorem moving_factor_smooth (l : StepLabel G G') (hl : l ∈ C)
    (hgood : X.IsGood s (X.supp l)) {j : ℕ} (A : Fin j → G' → Skew n) :
    ContDiffAt ℝ r (fun z => X.factor {s with
      V := rotateSpins A z s.V
      q := X.moveInput (heldSites X s C) A z s.q} l) 0 := by
  by_cases hchart : ∃ o, l = .chart o
  · obtain ⟨o,rfl⟩ := hchart
    simp only [movingChart_eq]
    exact movingChart_smooth X s hcut (heldSites X s C) A o
  · have hn (o : G') : l ≠ .chart o := fun he => hchart ⟨o,he⟩
    simp only [factor_movement X s C hg hc havg hM hR hu hmask hm hB hsym hF hK l hl hn]
    exact factor_smooth X s hcut hw hno hu hKc l (hB l hl) hgood A

include hg hc havg hM hR hu hmask hm hB hsym hF hK hcut hw hno hKc in
theorem moving_factor_jets (hr : r ≤ 8) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hpow : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → 𝕜) (x : E) (p : Fin 3) (w d : ℝ), 0 ≤ w → w ≤ 1 → 0 ≤ d →
      ContDiffAt ℝ r f x →
      (∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ w * d ^ j) →
      ContDiffAt ℝ r (StepOn.powerPart p ∘ f) x ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f) x‖ ≤
        (C₀ * w ^ (p.val + 1)) * (4 * d) ^ j)
    (hw' : ∀ κ o P, w κ o P ≤ 1)
    {N : Finset G → Finset (EdgeOf G) → ℝ} (hN : ∀ P J, 0 ≤ N P J)
    (hN' : ∀ P J q, ‖X.K P J q‖ ≤ N P J) (hW : 0 < X.W)
    (l : StepLabel G G') (hl : l ∈ C) (hgood : X.IsGood s (X.supp l))
    {j : ℕ} (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖) :
    let f := fun z => X.factor {s with
      V := rotateSpins A z s.V
      q := X.moveInput (heldSites X s C) A z s.q} l
    let d := (D + 4) * (j + 1 : ℝ) * ((X.free s.B s.m).card + 1)
    ContDiffAt ℝ r f 0 ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k f 0‖ ≤ factorEnvelope X s C₀ w N l * d ^ k := by
  classical
  intro f d
  by_cases hchart : ∃ o, l = .chart o
  · obtain ⟨o,rfl⟩ := hchart
    have he : f = fun z => (movingChart X s (heldSites X s C) A o z : 𝕜) :=
      funext (movingChart_eq X s (heldSites X s C) A o)
    rw [he]
    by_cases hfail : X.Fails s (.chart o)
    · refine ⟨movingChart_smooth X s hcut _ A o,fun k hk => ?_⟩
      simp only [factorEnvelope,ite_eq_left hfail,one_mul]
      refine (movingChart_bound X s hcut hr _ A o hA k hk).trans ?_
      apply pow_le_pow_left₀ (by positivity [hcut.one_le])
      dsimp [d]
      have hD := hcut.one_le
      gcongr <;> first | positivity | linarith
    · simpa [factorEnvelope,hfail] using zero_germ_bound (r := r)
        (movingChart_zero_germ X s (heldSites X s C) A o hu hKc hfail) d
  · have hn (o : G') : l ≠ .chart o := fun he => hchart ⟨o,he⟩
    have he : f = fun z => X.factor {s with V := rotateSpins A z s.V} l :=
      funext (factor_movement X s C hg hc havg hM hR hu hmask hm hB hsym hF hK l hl hn A)
    rw [he]
    exact factor_jet_bound X s hr hcut hC₀ hpow hw hw' hN hN'
      hno hu hKc hW l (hB l hl) hgood A hA

include hg hc havg hM hR hu hmask hm hB hsym hF hK hcut hw hno hKc in
theorem moving_integrand_smooth (hgood : ∀ l ∈ C, X.IsGood s (X.supp l))
    (act : Finset (EdgeOf G)) (choice : G' → Option Lattice)
    (hchoice : ∀ Y k, choice Y = some k → k ∈ X.g.block)
    (M : ℝ) (hmark : JetAt 8 X.u' (fun V => X.marked {s with V := V} act choice) s.V M)
    (hr : r ≤ 8) {j : ℕ} (A : Fin j → G' → Skew n) :
    ContDiffAt ℝ r (fun z =>
      let t := {s with
        V := rotateSpins A z s.V
        q := X.moveInput (heldSites X s C) A z s.q}
      (X.marked t act choice : 𝕜) * ∏ l ∈ C, X.factor t l) 0 := by
  have hmark' : ContDiffAt ℝ r (fun z => (X.marked {s with
      V := rotateSpins A z s.V
      q := X.moveInput (heldSites X s C) A z s.q} act choice : 𝕜)) 0 := by
    simp only [marked_movement X s C hg hc havg hM hR hu hmask hm hB act choice hchoice A]
    exact (cast_deriv (𝕜 := 𝕜) ((hmark.1 j A).of_le (by exact_mod_cast hr))).1
  exact hmark'.mul (contDiffAt_prod fun l hl =>
    moving_factor_smooth X s C hg hc havg hM hR hu hmask hm hB hsym hF hK hcut hw hno hKc
      l hl (hgood l hl) A)

include hg hc havg hM hR hu hmask hm hB hsym hF hK hcut hw hno hKc in
theorem moving_integrand_jets (hr : r ≤ 8) {C₀ M : ℝ} (hC₀ : 1 ≤ C₀)
    (hpow : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → 𝕜) (x : E) (p : Fin 3) (w d : ℝ), 0 ≤ w → w ≤ 1 → 0 ≤ d →
      ContDiffAt ℝ r f x →
      (∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ w * d ^ j) →
      ContDiffAt ℝ r (StepOn.powerPart p ∘ f) x ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f) x‖ ≤
        (C₀ * w ^ (p.val + 1)) * (4 * d) ^ j)
    (hw' : ∀ κ o P, w κ o P ≤ 1)
    {N : Finset G → Finset (EdgeOf G) → ℝ} (hN : ∀ P J, 0 ≤ N P J)
    (hN' : ∀ P J q, ‖X.K P J q‖ ≤ N P J) (hW : 0 < X.W)
    (hgood : ∀ l ∈ C, X.IsGood s (X.supp l))
    (act : Finset (EdgeOf G)) (choice : G' → Option Lattice)
    (hchoice : ∀ Y k, choice Y = some k → k ∈ X.g.block)
    (hM' : 0 ≤ M) (hmark : JetAt 8 X.u'
      (fun V => X.marked {s with V := V} act choice) s.V M)
    {j : ℕ} (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖) :
    let f := fun z => let t := {s with
      V := rotateSpins A z s.V
      q := X.moveInput (heldSites X s C) A z s.q}
      (X.marked t act choice : 𝕜) * ∏ l ∈ C, X.factor t l
    let d := (D + 4) * (j + 1 : ℝ) * ((X.free s.B s.m).card + 1)
    ContDiffAt ℝ r f 0 ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k f 0‖ ≤
        (M * ∏ l ∈ C, factorEnvelope X s C₀ w N l) * (j + C.card * d) ^ k := by
  classical
  intro f d
  let t := fun z => {s with
    V := rotateSpins A z s.V
    q := X.moveInput (heldSites X s C) A z s.q}
  have hd : 0 ≤ d := by dsimp [d]; positivity [hcut.one_le]
  have hF' l hl := moving_factor_jets X s C hg hc havg hM hR hu hmask hm hB
    hsym hF hK hcut hw hno hKc hr hC₀ hpow hw' hN hN' hW l hl (hgood l hl) A hA
  have hb l := factorEnvelope_nonneg X s (zero_le_one.trans hC₀)
    (fun κ => (hw κ).nonneg) hN l
  obtain ⟨hp,hp'⟩ := product_deriv_bound (f := fun l z => X.factor (t z) l)
    (a := factorEnvelope X s C₀ w N) (c := fun _ => d) (r := r) (x := 0) C
    (fun l _ => hb l) (fun _ _ => hd) (fun l hl => (hF' l hl).1)
    (fun l hl => (hF' l hl).2)
  have hm' : JetAt r X.u' (fun V => X.marked {s with V := V} act choice) s.V M :=
    ⟨fun k A => (hmark.1 k A).of_le (by exact_mod_cast hr),
      fun k hk A hA => hmark.2 k (hk.trans hr) A hA⟩
  obtain ⟨hmc,hmb⟩ := cast_deriv (𝕜 := 𝕜) (hm'.1 j A)
  have he : (fun z => (X.marked (t z) act choice : 𝕜)) =
      fun z => (X.marked {s with V := rotateSpins A z s.V} act choice : 𝕜) :=
    funext fun z => congrArg (fun v : ℝ => (v : 𝕜))
      (marked_movement X s C hg hc havg hM hR hu hmask hm hB act choice hchoice A z)
  have hM'' (k : ℕ) (hk : k ≤ r) :
      ‖iteratedFDeriv ℝ k (fun z => (X.marked (t z) act choice : 𝕜)) 0‖ ≤
        M * (j : ℝ) ^ k := by
    rw [he,hmb k hk]
    exact jetAt_opNorm hm' A hA k hk
  obtain ⟨hs,hs'⟩ := pair_deriv_bound hM'
    (Finset.prod_nonneg fun l _ => hb l) (Nat.cast_nonneg j)
    (Finset.sum_nonneg fun _ _ => hd) (he.symm ▸ hmc) hp hM'' hp'
  refine ⟨hs,fun k hk => ?_⟩
  simpa [Finset.sum_const,nsmul_eq_mul] using hs' k hk

end Bounds

end SigmaModel.IntegralBase




