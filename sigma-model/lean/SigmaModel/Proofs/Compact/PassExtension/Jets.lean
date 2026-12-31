module

public import SigmaModel.Proofs.Compact.PassExtension.JetCutoffs
public import SigmaModel.Proofs.Compact.PassExtension.JetInterpolation

/-! CompactPassJets, P2:L1510, L1760. -/

public section

namespace SigmaModel
open Compact CompactPass LiftFlatScore CompactLocalCentres Filter
open scoped Topology

theorem CompactPassJets.proof : CompactPassJets.Stmt := by
  intro n hn φ hφ d hd cτ cm L j₀ M hL C C₁ c₁ C₂ c₂ η Ader hC _ _ hC₂ _ hη
  obtain ⟨Bs, hBs, hspin⟩ := uniform_spin_jets n
  obtain ⟨Bc, hBc, hcentre⟩ := uniform_centre_jets n η hη Ader
  let A := max Bs Bc
  have hA : 1 ≤ A := hBs.trans (le_max_left _ _)
  let H : ℝ := (2 * (2 * (M + j₀ + d.rcut + 3) + 1) ^ 2 : ℕ) / (4 : ℝ)
  let J : ℝ := C * max 1 (d.h ^ (-1 / 4 : ℝ)) * d.kpen ^ (1 / 4 : ℝ) *
    (max 2 C₂) ^ (3 / 2 : ℝ) * max 2 C₂
  have hJ : 0 ≤ J := by
    dsimp [J]
    have := Real.rpow_nonneg hd.2.1.le (1 / 4 : ℝ)
    have := Real.rpow_nonneg (show 0 ≤ max 2 C₂ by positivity) (3 / 2 : ℝ)
    positivity
  obtain ⟨Bu, hBu, hcost⟩ := uniform_cost n d hd A H J hA (by positivity) hJ
  obtain ⟨Bf, hBf, hcut⟩ := uniform_cutoff n d hd A hA
  obtain ⟨Bg, hBg, hguard⟩ := uniform_guard n (τ := d.τ) hd.2.2.2.2.1
    cτ cm (passRadius M j₀ d.rcut) A hA
  let F : ℝ := ((9 : ℕ).factorial : ℝ)
  let K := max Bg (max (F * Bu) (F * Bf))
  have hK : 1 ≤ K := hBg.trans (le_max_left _ _)
  let B := 1 + K + K ^ 2 * (2 + F * K) ^ 9
  refine ⟨B, by dsimp [B, F]; positivity, ?_⟩
  intro g hg hLg hsize
  dsimp only
  intro halloc S hS hSjet hdom b θ hb hθ hθ' j r m hm hm₉ I v hv
  have hLg' : 10 ≤ g.L := hLg ▸ hL
  let D : RawData g n := {
    φ := φ
    d := d
    A := Allocation.literal g d C (g.aCoeff C₁ c₁ C₂ c₂ d.τ M) (g.bCoeff φ C₂)
    S := S
    M := M
    j₀ := j₀
    legal := hg
    centre := hS
    Hlocal := H_support g hg d C C₁ c₁ C₂ c₂ φ M
    Jlocal := J_support g d C C₁ c₁ C₂ c₂ φ M
  }
  let w : Joint g n := fun i => (r i : Amb n)
  have hw (i : g.X ⊕ g.Y) : ‖w i‖ = 1 := by simp [w]
  have hnz (i : g.X ⊕ g.Y) : w i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  let G := ambientGuard (φ := φ) (n := n) cτ cm (passRadius M j₀ d.rcut) j
  let U := normalizedExtension (fun r : Config (g.X ⊕ g.Y) n =>
    D.A.extendedPass φ d cτ cm (passRadius M j₀ d.rcut) b θ S j
      (fun x => r (.inl x)) (fun Y => r (.inr Y)))
  have he : U =ᶠ[𝓝 w] (fun z => extendPass (G z) (D.ambientRaw b θ j z)) :=
    D.extended_eventually cτ cm b θ j w hnz
  have hnorm : ‖iteratedFDeriv ℝ m U w‖ ≤ B * b ^ m := by
    by_cases hzero : ∀ᶠ z in 𝓝 w, G z = 0
    · have he' : U =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
        filter_upwards [he, hzero] with z hz hgz
        rw [hz]
        simp [extendPass, hgz]
      rw [(he'.iteratedFDeriv ℝ m).eq_of_nhds]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity
    · obtain ⟨R⟩ := D.rawRead hd hLg' hφ hsize cτ cm b θ j w hnz hzero
      let w' := readSites R.map w
      have hw' (i : g.X ⊕ g.Y) : ‖w' i‖ = 1 := hw (R.map i)
      obtain ⟨hf,hc⟩ := hspin g w' hw'
      have hfields : FieldJets D w' A := ⟨fun x => (hf x).mono (le_max_left _ _),
        fun Y => (hc Y).mono (le_max_left _ _),
        fun x => (hcentre g D hSjet w' hw' R.chart x).mono (le_max_right _ _)⟩
      have hu := hcost g D rfl hLg' hφ halloc
        (fun a => D.H_mass halloc a)
        (fun a => J_mass g hg hLg' φ hφ d hd C C₁ c₁ C₂ c₂ hC hC₂ M a)
        w' hfields R.means θ hθ hθ' j
      have hcutoff := hcut g D rfl w' hfields j
      let u := fun z : Joint g n => D.cost θ j (fineSpin (readSites R.map z))
        (coarseSpin (readSites R.map z)) (D.centreSpin (readSites R.map z))
      let c := fun z : Joint g n => D.cutoff j (fineSpin (readSites R.map z))
        (coarseSpin (readSites R.map z)) (D.centreSpin (readSites R.map z))
      have hu' : JetAt 9 u w K := (jet_readSites R.map hu).mono
        ((le_max_left (F * Bu) (F * Bf)).trans (le_max_right _ _))
      have hc' : JetAt 9 c w K := (jet_readSites R.map hcutoff).mono
        ((le_max_right (F * Bu) (F * Bf)).trans (le_max_right _ _))
      obtain ⟨hfw,hcw⟩ := hspin g w hw
      have hG' : JetAt 9 G w K := (hguard g φ hg hLg' hφ w
        (fun x => (hfw x).mono (le_max_left _ _))
        (fun Y => (hcw Y).mono (le_max_left _ _)) j).mono (le_max_left _ _)
      have hu₀ : 0 ≤ u w := D.cost_nonneg_read hn hLg' hφ hd halloc hsize hdom
        cτ cm b θ (by linarith) hθ hθ' j w hnz hzero R hu'.smooth.continuousAt
      have he' : U =ᶠ[𝓝 w] fun z => extendPass (G z) (Real.exp (-b * u z) * c z) := by
        filter_upwards [he, nonzero_nhds hnz] with z hz hn
        rw [hz]
        rw [← R.agree z hn]
        rfl
      rw [(he'.iteratedFDeriv ℝ m).eq_of_nhds]
      exact interpolation_jet hK hb hG' hu' hc' hu₀ m hm₉
  change |iteratedFDeriv ℝ m U w (fun i => Pi.single (I i) (v i))| ≤ B * b ^ m
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ m U w).le_opNorm _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hnorm
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  by_cases hx : x = I i
  · subst x
    simpa using hv i
  · simp [hx]

end SigmaModel


