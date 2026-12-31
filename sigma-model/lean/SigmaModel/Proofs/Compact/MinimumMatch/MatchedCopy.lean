module

public import SigmaModel.Proofs.Compact.MinimumMatch.CopyComparison
public import SigmaModel.Proofs.Compact.MinimumMatch.PatchData
public import SigmaModel.Proofs.Compact.MinimumMatch.MatchedResidual

/-! Comparison of the copied minimum in the common patch, P2:L1069–1074. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- The matched singleton increment comparison can be applied throughout the inner
patch when the spins were copied on the middle patch. -/
theorem matched_patch_increment {g g' : Grid} {n : ℕ} (φ : ℝ → ℝ) (hφ : IsBump φ)
    (I : Incoming g n) (I' : Incoming g' n)
    {b τ C agr h Dk : ℝ} (hb : 1 ≤ b) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hC : 0 ≤ C) (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (hdom' : g'.CoordinateDomain (n := n) φ I'.K τ)
    (V : Config g.Y n) (V' : Config g'.Y n) (hV : V ∈ chart (8 * τ))
    (hV' : V' ∈ chart (8 * τ)) (T : Config g.X n) (T' : Config g'.X n)
    (hT : ∀ x, (T x : Amb n) = g.T φ I.K V x)
    (hT' : ∀ x, (T' x : Amb n) = g'.T φ I'.K V' x)
    (z : TangentCoords T) (u' : TangentCoords T')
    (hz : ∀ y, ‖z y‖ ≤ τ / 128) (hu' : ∀ y, ‖u' y‖ ≤ τ / 1024)
    (hmin' : ∀ w : TangentCoords T', (∀ y, ‖w y‖ ≤ τ / 32) →
      g'.W φ b I'.U V' u' ≤ g'.W φ b I'.U V' w)
    {x : g.X} {x' : g'.X} {l s₀ : ℕ} (p : MatchedPatch g g' x x' l)
    (hr : ComparisonRadii g.L l s₀ Dk τ)
    (hinc : IncrementMatch p.m.sameGrid τ C agr s₀ I.U I'.U)
    (hagree : ∀ Y : neighbourhood ({g.index x} : Finset g.Y) (2 * l + g.L + 4),
      siteDist (g.index x) Y ≤ l → V Y = V' (p.m.equiv Y))
    (hcopy : ∀ y, siteDist (g.index x) (g.index y) ≤ l / 4 →
      Bg.spinGraphChart (T y) (z y) = Bg.spinGraphChart (T' (p.map y)) (u' (p.map y)))
    (hpole : ∀ y, siteDist (g.index x) (g.index y) ≤ l / 4 →
      ‖(T y : Amb n) - T' (p.map y)‖ ≤ h ^ 2)
    (hh : 0 < h) (hhτ : h ≤ τ / 1024)
    (hdec : Real.exp (-agr * (g.L * (l / 32) : ℕ)) ≤ h ^ 2)
    (y : g.X) (hy : siteDist (g.index x) (g.index y) ≤ l / 8)
    (v : Bg.SpinTangent (T y)) (hv : ‖v‖ ≤ 1) :
    -((C + 4) * h ^ 2) ≤ g.W φ b I.U V (z + Pi.single y (h • v)) - g.W φ b I.U V z := by
  let y₀ : FinePatch g (g.index x) l := ⟨y, p.mem y (hy.trans (by omega))⟩
  let s := g.L * (l / 32)
  have htl : l / 8 ≤ l := by omega
  have hsl : s + 4 * (g.L + 1) ≤ g.L * (l - l / 8) :=
    hr.margin₃.trans (Nat.mul_le_mul_left _ (by omega))
  let m := p.singleton y₀ (l / 8) s htl hy hsl
  have hcopy' (w : neighbourhood ({y} : Finset g.X) s) :
      Bg.spinGraphChart (T w) (z w) =
        Bg.spinGraphChart (T' (m.equiv w)) (u' (m.equiv w)) := by
    have hw := fine_neighbourhood_in_patch g p.legal (g.index x) y w.val (l / 4) (l / 8)
      s hr.inner hr.margin₃ hy ((mem_single_neighbourhood _ _ _).1 w.property)
    have hwd : siteDist (g.index x) (g.index w.val) ≤ l / 4 := by
      rw [Bg.PathGeometry.dist_comm]
      exact (mem_single_neighbourhood _ _ _).1 hw
    have hm : (m.equiv w).val = p.map w.val :=
      p.singleton_apply y₀ (l / 8) s htl hy hsl w
    rw [hm]
    exact hcopy w.val hwd
  have hn := patch_noise_increment p.legal p.legal' p.margin p.m p.side p.same p.cross
    p.regular p.size y₀ (l / 8) s htl hy hsl hr.block φ hφ V V'
    (p.profile_agreement V V' hagree y₀)
  have hp := hpole y (hy.trans hr.inner)
  rw [p.map_eq y₀] at hp
  have hbound := matched_increment_lower φ I I' hb hτ hτ1 hdom hdom' V V' hV hV'
    T T' hT hT' z u' hz hu' hmin' y (p.equiv y₀).val s s₀ hr.inc p.m.sameGrid m rfl
    hinc hcopy' hn hp hh hhτ v hv
  have h₁ := mul_le_mul_of_nonneg_left hdec hC
  have h₂ : 4 * h ^ 2 / b ≤ 4 * h ^ 2 := div_le_self (by positivity) hb
  linarith

/-- Convert the pole estimate into a bound on the two minima. -/
theorem matched_minimum_from_poles {g g' : Grid} {n : ℕ} (φ : ℝ → ℝ) (hφ : IsBump φ)
    (I : Incoming g n) (I' : Incoming g' n)
    {b τ C agr a ε G H k B Dk : ℝ} (hb : 1 ≤ b) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hC : 0 ≤ C) (ha : 0 < a) (hε : 0 < ε) (hG : 0 < G) (hH : 1 ≤ H)
    (_hk : 0 < k) (hkε : 2 * k ≤ ε / 8) (hka : 2 * k ≤ agr / 64) (hagr : 0 < agr)
    (hB : 0 < B) (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (hdom' : g'.CoordinateDomain (n := n) φ I'.K τ)
    (V : Config g.Y n) (V' : Config g'.Y n) (hV : V ∈ chart (8 * τ))
    (hV' : V' ∈ chart (8 * τ)) (T : Config g.X n) (T' : Config g'.X n)
    (hT : ∀ x, (T x : Amb n) = g.T φ I.K V x)
    (hT' : ∀ x, (T' x : Amb n) = g'.T φ I'.K V' x)
    (u : TangentCoords T) (u' : TangentCoords T')
    (hu : ∀ y, ‖u y‖ ≤ τ / 1024) (hu' : ∀ y, ‖u' y‖ ≤ τ / 1024)
    (hmin : ∀ w : TangentCoords T, (∀ y, ‖w y‖ ≤ τ / 32) →
      g.W φ b I.U V u ≤ g.W φ b I.U V w)
    (hmin' : ∀ w : TangentCoords T', (∀ y, ‖w y‖ ≤ τ / 32) →
      g'.W φ b I'.U V' u' ≤ g'.W φ b I'.U V' w)
    (hc : ChartControl g φ I b τ a ε G V T)
    {x : g.X} {x' : g'.X} {l s₀ : ℕ} (p : MatchedPatch g g' x x' l)
    (hr : ComparisonRadii g.L l s₀ Dk τ)
    (hinc : IncrementMatch p.m.sameGrid τ C agr s₀ I.U I'.U)
    (hagree : ∀ Y : neighbourhood ({g.index x} : Finset g.Y) (2 * l + g.L + 4),
      siteDist (g.index x) Y ≤ l → V Y = V' (p.m.equiv Y))
    (hMass : ∑ y, Real.exp (-ε * siteDist (g.index x) (g.index y)) ≤ B)
    (hpole : ∀ y, siteDist (g.index x) (g.index y) ≤ l / 4 →
      ‖(T y : Amb n) - T' (p.map y)‖ ≤ (H * Real.exp (-k * l)) ^ 2)
    (hpole₀ : ‖(T x : Amb n) - T' x'‖ ≤ H * Real.exp (-k * l)) :
    ‖Bg.spinGraphChart (T x) (u x) - Bg.spinGraphChart (T' x') (u' x')‖ ≤
      (5 + 3 * Real.sqrt (B * ((C + 4 + G) ^ 2 + G ^ 2)) / a) *
        (H * Real.exp (-k * l)) := by
  classical
  let h := H * Real.exp (-k * l)
  have hh : 0 < h := by dsimp [h]; positivity
  have hpow : Real.exp (-2 * k * l) ≤ h ^ 2 := by
    calc
      _ = (Real.exp (-k * l)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := by
        dsimp only [h]
        gcongr
        exact le_mul_of_one_le_left (Real.exp_nonneg _) hH
  by_cases hlarge : 1024 * h ≤ τ
  · have hhτ : h ≤ τ / 1024 := by linarith
    obtain ⟨z, hz, hcopy⟩ := copy_inner_patch T T' u' p.map
      (fun y => siteDist (g.index x) (g.index y) ≤ l / 4) hτ hτ1 hh.le hhτ hu' hpole
    have hur : (l : ℝ) / 64 ≤ (g.L * (l / 32) : ℕ) := by
      have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by have := p.legal.2.1; omega)
      have h := mul_le_mul_of_nonneg_right hL1 (show 0 ≤ (l : ℝ) by positivity)
      linarith [hr.radius]
    have hdec : Real.exp (-agr * (g.L * (l / 32) : ℕ)) ≤ h ^ 2 := by
      refine (Real.exp_le_exp.mpr ?_).trans hpow
      have h₁ := mul_le_mul_of_nonneg_left hur hagr.le
      have h₂ := mul_le_mul_of_nonneg_right hka (show 0 ≤ (l : ℝ) by positivity)
      linarith
    have htail (y : g.X) (hy : l / 8 < siteDist (g.index x) (g.index y)) :
        Real.exp (-ε * siteDist (g.index x) (g.index y)) ≤ h ^ 2 := by
      refine (Real.exp_le_exp.mpr ?_).trans hpow
      have hd : (l : ℝ) ≤ 8 * (siteDist (g.index x) (g.index y) : ℝ) := by
        exact_mod_cast (show l ≤ 8 * siteDist (g.index x) (g.index y) by omega)
      have h₁ := mul_le_mul_of_nonneg_left hd hε.le
      have h₂ := mul_le_mul_of_nonneg_right hkε (show 0 ≤ (l : ℝ) by positivity)
      linarith
    have hbound := copied_spin_bound hc ha hε hG.le (by positivity : 0 ≤ C + 4)
      hB.le hτ hτ1 hh hhτ u z hu hz hmin x (l / 8) hMass htail
      (matched_patch_increment φ hφ I I' hb hτ hτ1 hC hdom hdom' V V' hV hV'
        T T' hT hT' z u' hz hu' hmin' p hr hinc hagree hcopy hpole hh hhτ hdec)
    have hx := hcopy x (by simp [siteDist])
    rw [p.map_centre] at hx
    rw [hx] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hh.le)
  · have hbound :
        ‖Bg.spinGraphChart (T x) (u x) - Bg.spinGraphChart (T' x') (u' x')‖ ≤
          2 * ‖u x‖ + h + 2 * ‖u' x'‖ := by
      calc
        _ ≤ ‖Bg.spinGraphChart (T x) (u x) - T x‖ +
            ‖(T x : Amb n) - T' x'‖ +
            ‖(T' x' : Amb n) - Bg.spinGraphChart (T' x') (u' x')‖ :=
          (norm_sub_le_norm_sub_add_norm_sub _ (T' x' : Amb n) _).trans
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (T x : Amb n) _) le_rfl)
        _ ≤ _ := add_le_add (add_le_add (graph_chord (T x) (u x) (by linarith [hu x]))
          hpole₀) (by rw [norm_sub_rev]; exact graph_chord (T' x') (u' x') (by linarith [hu' x']))
    exact hbound.trans ((show 2 * ‖u x‖ + h + 2 * ‖u' x'‖ ≤ 5 * h by
      linarith [hu x, hu' x', lt_of_not_ge hlarge]).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hh.le))

end SigmaModel.CompactMinimumComparison
