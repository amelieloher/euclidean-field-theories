module

public import SigmaModel.Proofs.Cal.ResidualAgreement.Stage

/-!
# Window comparison for CalResidualAgreement

P2:L4693–4697. The two centre-pinned laws share their free-spin coordinates. Their
exponents have the increment bound on a ball around the free window.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open SigmaModel.Cal SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.CalResidualAgreement

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {i : Fin s.J}

theorem compare_centres (S : StageFacts D r i) {K v : ℝ} (hlog : LogIncrements D r i K v)
    (hK : 0 ≤ K) (hσ : 0 < r.t.σ) (hb : 0 ≤ D.b i.val)
    (A : Finset (s.grid hs true i).Y) (hA : A.Nonempty) (radius : ℕ)
    (hl : r.s₀ + 2 * r.j ≤ radius / 3)
    (V V' : Level s true i.succ)
    (hV : ∀ y ∈ Compact.neighbourhood A radius, V y = V' y) :
    let g := s.grid hs true i
    let l := radius / 3
    let B := Compact.neighbourhood A l
    let C := (D.laws true).centres i
    let U := (D.laws true).U i.castSucc
    let Z := (D.laws true).Zstep i
    let b := D.b i.val
    let read := fun q : Level s true i.castSucc => fun x : freeSites g A => q x.val
    FibreData B r.φ r.t b U C Z V → FibreData B r.φ r.t b U C Z V' →
    Bg.tv ((pinned D r i B V (fun x => C V x.val)).map read)
      ((pinned D r i B V' (fun x => C V' x.val)).map read) ≤
      ENNReal.ofReal (2 * (b * (freeSites g B).card * Real.exp (-r.η * l) +
        K * B.card * Real.exp (-v * l))) := by
  intro g l B C U Z b read hF hF'
  have hl₁ : 3 * l ≤ radius := by dsimp only [l]; omega
  have hAB : A ⊆ B := fun y hy => Compact.mem_nbhd.mpr ⟨y, hy, by simp [siteDist]⟩
  have hB := hA.mono hAB
  have hN : Compact.neighbourhood B l ⊆ Compact.neighbourhood A (l+l) := by
    intro y hy
    obtain ⟨z, hz, hd⟩ := Compact.mem_nbhd.mp hy
    exact Compact.nbhd_of_dist hz hd
  have hC (x : g.X) (hx : g.index x ∈ Compact.neighbourhood B l) : C V x = C V' x :=
    centres_agree S.centres hV (hN hx) (by omega)
  have hVV' (y : g.Y) (hy : y ∈ Compact.neighbourhood B l) : V y = V' y :=
    hV y (Compact.nbhd_mono (by omega : l + l ≤ radius) (hN hy))
  exact pinned_density_tv hAB hσ hF hF'
    (fun x hx => by
      change g.index x ∈ B at hx
      exact hC x (Compact.mem_nbhd.mpr ⟨g.index x, hx, by simp [siteDist]⟩))
    (by dsimp only [b]; positivity) (pinned_oscillation S hlog hb B (by omega)
      hB V V' hVV' hC)

theorem exterior_fibre (S : StageFacts D r i)
    {B : Finset (s.grid hs true i).Y} {V : Level s true i.succ}
    (hV : V ∈ levelSupport D r.t true i.succ)
    (K : Kernel (Level s true i.succ × Config (fixedSites (s.grid hs true i) B) s.n)
      (Level s true i.castSucc)) [IsMarkovKernel K]
    (hK : ∀ a, pinnedAdmissible B r.t ((D.laws true).centres i) V a →
      let w := pinnedWeight B r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
        ((D.laws true).centres i) ((D.laws true).Zstep i) V a
      Integrable w (productUnif (freeSites (s.grid hs true i) B) s.n) ∧
        0 < ∫ u, w u ∂productUnif (freeSites (s.grid hs true i) B) s.n ∧
        K (V,a) = pinned D r i B V a)
    (hdis : (Cal.residual D r i V).map (fun q => (CalReverseMGF.fixedRead B q, q)) =
      ((Cal.residual D r i V).map (CalReverseMGF.fixedRead B)) ⊗ₘ
        (K.comap (fun a => (V,a)) measurable_prodMk_left))
    (hσ : 0 ≤ r.t.σ) {A : Finset (s.grid hs true i).Y} {e : ℝ} (he : 0 ≤ e)
    (hE : ∀ a a', pinnedAdmissible B r.t ((D.laws true).centres i) V a →
      pinnedAdmissible B r.t ((D.laws true).centres i) V a' →
      let read := fun (q : Level s true i.castSucc) (x : freeSites (s.grid hs true i) A) =>
        q x.val
      (Bg.tv ((pinned D r i B V a).map read)
        ((pinned D r i B V a').map read)).toReal ≤ e) :
    let a₀ := fun x : fixedSites (s.grid hs true i) B => (D.laws true).centres i V x.val
    let read := fun q : Level s true i.castSucc => fun x : freeSites (s.grid hs true i) A => q x.val
    FibreData B r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
      ((D.laws true).centres i) ((D.laws true).Zstep i) V ∧
    Bg.tv ((Cal.residual D r i V).map read) ((pinned D r i B V a₀).map read) ≤
      ENNReal.ofReal e := by
  intro a₀ read
  have ha₀ : pinnedAdmissible B r.t ((D.laws true).centres i) V a₀ := by
    intro x
    simp only [a₀, sub_self, norm_zero]
    positivity
  obtain ⟨hint, hpos, -⟩ := hK a₀ ha₀
  have := (S.residual V hV).1
  refine ⟨⟨S.disk V hV, S.positive V, hint, hpos⟩, ?_⟩
  exact window_tv_pinned B V a₀ K (S.residual V hV).2 ha₀ (fun a ha => (hK a ha).2.2)
    hdis (Measurable.of_eval fun _ => measurable_pi_apply _) he (fun a ha => hE a a₀ ha ha₀)

end SigmaModel.CalResidualAgreement
