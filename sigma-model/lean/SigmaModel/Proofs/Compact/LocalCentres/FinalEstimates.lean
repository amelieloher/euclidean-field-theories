module

public import SigmaModel.Proofs.Compact.LocalCentres.FamilyEstimates
public import SigmaModel.Proofs.Compact.LocalCentres.Majorant

/-!
# One-grid assembly of the centre bounds (P2:L1008–1016, L1084–1093)
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalCentres

structure CentreEstimateData (g : Grid) {n : ℕ} (φ : ℝ → ℝ) (I : Incoming g n)
    (b τ : ℝ) (j : ℕ) (δ Dmin ηmin Cev ηev Dloc ηloc a : ℝ) (Ader : ℕ → ℝ) where
  star : Config g.Y n → Config g.X n
  S : Config g.Y n → Config g.X n
  minimum : g.MinimumFamily φ b τ I star
  localCentres : g.LocalCentres τ j S
  smooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => (S V x : Amb n)))
    (ambientChart (chart (8 * τ)))
  jets : g.CentreJetBound (8 * τ) Cev ηev S 3
  starSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞)
    (normalizedExtension (fun V => (star V x : Amb n))) (ambientChart (chart (8 * τ)))
  starJets : g.CentreJetBound (8 * τ) Dmin ηmin star 3
  starDer : ∀ (e : Sph n) x Y v, jet (fun V => (star V x : Amb n))
    (fun _ => e) ![Y] ![v] = jet (fun V => g.T φ I.K V x) (fun _ => e) ![Y] ![v]
  aligned : ∀ (e : Sph n) x, S (fun _ => e) x = e
  locality : ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ x (l : ℕ), Dloc ≤ (l : ℝ) →
    (∀ Y, siteDist (g.index x) Y ≤ l → V Y = V' Y) →
    ‖(S V x : Amb n) - S V' x‖ ≤ 2 * Dloc * Real.exp (-ηloc * l)
  close : ∀ V ∈ chart (4 * τ), ∀ x, ‖(S V x : Amb n) - star V x‖ ≤ 6 * δ
  high : ∀ m, g.CentreJetBound (4 * τ) (Ader m) a S m

theorem centre_estimates_assemble {g : Grid} {n j : ℕ} {φ : ℝ → ℝ} {I : Incoming g n}
    {b τ t k δ σ Dmin ηmin Cev ηev Dloc ηloc a ρ cstar Cstar Cjet Bmajor Dfinal : ℝ}
    {Ader : ℕ → ℝ}
    (E : CentreEstimateData g φ I b τ j δ Dmin ηmin Cev ηev Dloc ηloc a Ader)
    (hτ : 0 < τ) (ht : 0 < t) (htt : t ≤ τ / 16) (ht₁ : t ≤ 1 / 4) (ht₂ : t ≤ τ ^ 4)
    (hδ : 6 * δ ≤ t ^ 2) (hδsqrt : 6 * δ ≤ Real.sqrt (k * δ) / 8)
    (hσ : Real.sqrt (k * δ) / 8 < σ / 2)
    (hCjet : 0 ≤ Cjet) (hCev : Cev ≤ Cjet) (hDmin : Dmin ≤ Cjet)
    (hρev : ρ ≤ ηev) (hρmin : ρ ≤ ηmin) (ha : a ≤ ηev)
    (_hD : 0 ≤ Dloc) (hDfinal : Cjet ≤ Dfinal) (hBfinal : Bmajor ≤ Dfinal)
    (hmajor : CentreMajorantEstimate n a ρ cstar ηloc Cjet Cstar (2 * Dloc) Bmajor)
    (hrow : ∀ x, ∑ Y, g.P φ I.K x Y = 1)
    (hP : ∀ x Y, |g.P φ I.K x Y| ≤ Cstar * Real.exp (-cstar * siteDist (g.index x) Y))
    (hpred : ∀ V ∈ chart (4 * τ), ∀ x,
      ‖g.predict φ I.K V x - (V (g.index x) : Amb n)‖ ≤ 1 / 4) :
    CompactCentreEstimates g φ I b τ k δ σ Dfinal a Ader j E.star E.S := by
  refine ⟨E.minimum, E.localCentres, ?_, E.high, ?_⟩
  · intro V hV x m hm hm' J v hv
    have h := E.jets V (fun e => (hV e).trans (by linarith)) x m hm hm' J v hv
    exact h.trans (mul_le_mul (hCev.trans hDfinal)
      (Real.exp_le_exp.mpr (by
        have hd := Nat.cast_nonneg (α := ℝ) (diameter (Fin.cons (g.index x) J))
        nlinarith only [ha,hd])) (by positivity) (hCjet.trans hDfinal))
  · intro V hV x
    refine ⟨(E.close V hV x).trans hδsqrt, hσ, ?_⟩
    have hj (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) (m : ℕ)
        (hm : 1 ≤ m) (hm' : m ≤ 2) (J : Fin m → g.Y) (v : Fin m → Amb n)
        (hv : ∀ i, ‖v i‖ ≤ 1) :
        ‖jet (fun V => (E.S V x : Amb n)) V J v‖ ≤
          Cjet * Real.exp (-ρ * diameter (Fin.cons (g.index x) J)) ∧
        ‖jet (fun V => (E.star V x : Amb n)) V J v‖ ≤
          Cjet * Real.exp (-ρ * diameter (Fin.cons (g.index x) J)) := by
      have hd := Nat.cast_nonneg (α := ℝ) (diameter (Fin.cons (g.index x) J))
      constructor
      · exact (E.jets V hV x m hm (hm'.trans (by norm_num)) J v hv).trans
          (mul_le_mul hCev (Real.exp_le_exp.mpr (by nlinarith only [hρev,hd]))
            (by positivity) hCjet)
      · exact (E.starJets V hV x m hm (hm'.trans (by norm_num)) J v hv).trans
          (mul_le_mul hDmin (Real.exp_le_exp.mpr (by nlinarith only [hρmin,hd]))
            (by positivity) hCjet)
    have h := hmajor g φ I.K hrow hP τ t hτ ht htt ht₁ ht₂ x
      (fun V => E.S V x) (fun V => E.star V x) (E.smooth x) (E.starSmooth x) hj
      (fun V hV => (E.close V hV x).trans hδ) (fun e => E.aligned e x)
      (fun e Y v => E.starDer e x Y v)
      (fun V hV V' hV' l hl he => E.locality V hV V' hV' x l (by linarith) he)
      (fun V hV => hpred V hV x) V hV
    exact h.trans (mul_le_mul_of_nonneg_right hBfinal (by
      have := majorant_nonneg g a V x
      positivity))

end SigmaModel.CompactLocalCentres
