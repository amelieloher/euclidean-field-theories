module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.WedgeCopy
public import SigmaModel.Proofs.FieldLimit.LiftLocal.ObservedBound
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Rescale
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Terminal
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Numerics

/-! FieldLiftLocal, L8014–L8033: sum the neighboring-copy cell residuals for the
actual smooth field test. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FieldLiftLocalAux

open FormCalc CostLiftOne

/-- The averaged neighboring copy and the smooth field have a comparison bound
with the same constant as the normalized disjoint-cell estimate. -/
theorem cell_field_estimate (n : ℕ) (hn : 3 ≤ n) (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (T : ℕ → ℕ) [∀ i, NeZero (T i)]
      (J k : ℕ) (_hk : k ≤ J) (φ : ℝ → ℝ) (b Ag : ℕ → ℝ) (β r m : ℝ),
      0 < β → 1 ≤ m → r = m*(L : ℝ)^k →
      3 ≤ T 0 → 2*L^k ≤ T 0 →
      let X := rectChain T T
      let g := fun _ : ℕ => ordinaryGrid φ L
      X.IsCompatible g J → (∀ i < J, (g i).IsRegular Ag ∧ 0 < b i) →
      (∀ x : X.Grp k, x+(X.per k).step 0 ≠ x) →
      ∀ (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ), 1 ≤ S k →
      ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k) →
      ∀ (D h₀ : ℝ), 0 ≤ D → 0 < h₀ →
      (∀ a : Site (T 0) (T 0), MobCostDirectionBounds (n := n) (L := L) ρ c β S k a
        (2*p) (D*S k^(-(1/3 : ℝ)))) →
      (∀ a : Site (T 0) (T 0), MobTraceEnvelope (n := n) β (S k) a (L^k) h₀
        (2*p) (D*S k^(-(1/3 : ℝ)))) →
      (∀ z : Lattice, eLpNorm (fun q : X.LocHistory J n =>
        (q ⟨k,by omega⟩ ((X.per k).proj z) : Amb n) -
          meanDir (q 0) (square (fieldCorner (T 0) (T 0) (L^k) z) (L^k)))
        (ENNReal.ofReal (2*p)) (X.locHistoryLaw g b β J) ≤
          ENNReal.ofReal (D/Real.sqrt (S k))) →
      ∀ (ζ h f : E2 → ℝ) (u : Amb n), ‖u‖ = 1 →
      ∀ (o : Lattice) (Q : Finset (Site (T 0) (T 0))) (E : Finset Lattice),
        let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
        (∀ z ∉ E, w z = 0) →
        Set.InjOn (fun z => (X.per k).proj (o+z)) E →
        (∀ z ∈ E, square (fieldCorner (T 0) (T 0) (L^k) (o+z)) (L^k) ⊆ Q) →
        let G := fun q : Site (T 0) (T 0) → Amb n =>
          inner ℝ u (fieldSmoothAmbient (L := L) ρ c S k m ζ h f
            (fun x => q (fieldCorner (T 0) (T 0) (L^k) o+x)))
        let W := copyHat g b k (terminal (T := T) _hk o w u ((X.per k).step 0))
        let t := (L : ℝ)^k * Real.sqrt (S k/β)
        ContDiff ℝ (⊤ : ℕ∞) G ∧
          eLpNorm (fun η => ‖Real.sqrt (pointTime β r) • boxCls β Q (fieldGradient G) η -
            (m/t) • pointProjection β Q W η‖) (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
              ENNReal.ofReal (m*C*(1+D)*S k^(-(1/6 : ℝ))*Real.sqrt (∑ z : E,w z.val^2)) := by
  classical
  obtain ⟨C,hC,hcmp⟩ := selected_cell_comparison (n := n) hn p hp
  refine ⟨C,hC,?_⟩
  intro L _ T _ J k hk φ b Ag β r m hβ hm hr hR hfit X g hc hreg hx
    ρ c S hSk hy D h₀ hD hh₀ hdir htrace hobs ζ h f u hu o Q E w hw hinj hZ G W t
  let corn (z : E) := fieldCorner (T 0) (T 0) (L^k) (o+z.val)
  let Z (z : E) := square (corn z) (L^k)
  let V (z : E) := exteriorMean β (Z z)
    (forwardMean g b (fun q : X.LocHistory J n =>
      (q ⟨k,by omega⟩ ((X.per k).proj (o+z.val)+(X.per k).step 0) : Amb n)))
  let W' := fun q I => ∑ z : E, w z.val * cellRotation (Z z) u (V z) q I
  let F (z : E) := (cellScalar (L := L) ρ c S k (corn z) u) ∘ cellRestrict (Z z)
  let G₀ := fun q => ∑ z : E, w z.val * F z q
  have hV (z : E) := neighbor_mean_bound hn b Ag β (2*p) (D/Real.sqrt (S k))
    (by linarith) hk hc hreg (o+z.val) (hx _) (hobs _)
  have hW : W =ᵐ[torusLaw β (T 0) (T 0) n] W' :=
    neighbor_copy_cells (NeZero.pos L) b Ag β hn hc hreg ⟨k,by omega⟩ o E w hw hinj u hx
  have hdis := support_cells_disjoint (NeZero.pos L) hk hc o E hinj
  have hcmp' := hcmp L (T 0) β hβ ρ c S k hSk hR hfit u hu hy Q corn
    (fun z => hZ z.val z.property) hdis (fun z : E => w z.val) V
    (fun z => (hV z).1) (fun z => (hV z).2.1) (fun z => (hV z).2.2.1)
    D h₀ hD hh₀ (fun z => hdir (corn z)) (fun z => htrace (corn z))
    (fun z => (hV z).2.2.2)
  have hF (z : E) : ContDiff ℝ (⊤ : ℕ∞) (F z) :=
    (cellScalar_smooth ρ c S k (corn z) u (by omega) hy).comp (cellRestrict (Z z)).contDiff
  have hG₀ : ContDiff ℝ (⊤ : ℕ∞) G₀ :=
    ContDiff.sum fun z _ => contDiff_const.mul (hF z)
  have hGe : G = fun q => Real.sqrt (S k) * G₀ q := by
    rw [show G = _ from fieldSmooth_scalar_sum ρ c S k m ζ h f o u E hw]
    funext q
    unfold G₀ F
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [w,corn,Z,Function.comp_apply]
    ring
  refine ⟨hGe.symm ▸ contDiff_const.mul hG₀,?_⟩
  rw [hGe]
  have hscaled := field_cell_scale (by omega : 0 < n) β r m t (Real.sqrt (S k)) p
    (C*(1+D)*S k^(-(1/6 : ℝ))*Real.sqrt (∑ z : E,w z.val^2)) (by linarith)
    (field_time_scale (by linarith) (by linarith) hβ hr) Q W' G₀ hG₀ hcmp'
  have he := pointProjection_congr_ae (T := T) (by omega : 0 < n) β Q hW
  have he' : (fun η => ‖Real.sqrt (pointTime β r) •
      boxCls β Q (fieldGradient (fun q => Real.sqrt (S k)*G₀ q)) η -
        (m/t) • pointProjection β Q W η‖) =ᵐ[torusLaw β (T 0) (T 0) n]
      (fun η => ‖Real.sqrt (pointTime β r) •
        boxCls β Q (fieldGradient (fun q => Real.sqrt (S k)*G₀ q)) η -
          (m/t) • pointProjection β Q W' η‖) := he.mono fun η hη => by dsimp only; rw [hη]
  rw [eLpNorm_congr_ae he']
  refine hscaled.trans_eq ?_
  congr 1
  ring

end SigmaModel.FieldLiftLocalAux
