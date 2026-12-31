module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.ScaleData
public import SigmaModel.Proofs.Point.Return.LiftData

/-! FieldLiftLocal, L7999–L8008: geometric and derivative majorants for the
same one-step lift family. -/

public section

namespace SigmaModel.FieldLiftLocalAux

open CostLiftOne

/-- Apply the one-step gradient estimate to the matched data at each scale. -/
theorem majorized_family {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} {F : FormClass}
    {K : StepRules} {A : ℝ} {σ : ℕ → ℕ → ℝ} (hr : LocRegularRules K φ L Ag A σ)
    {d : ℕ → ℕ} {c C : ℝ} {P H Dlog M₀ : ℝ} (hH : 2 ≤ H) (hM : 0 < M₀)
    (Jorder : ℕ) (Cjet : ℕ → ℝ) (ρ H' bg : ℝ)
    (hGrad : ∀ D : LiftStepData n L, bg ≤ D.strength → D.order = Jorder → D.upper = C →
      D.IsLocal φ Ag F σ A d Cjet →
      (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
      D.strength/2 ≤ D.nextStrength → D.nextStrength ≤ 2*D.strength →
      ∀ X i, LiftPatchPeriod D X i → LiftStepMajorized X D.grid i (D.kernel X i) ρ H') :
    ∃ B₁ : ℝ, 1 < B₁ ∧
      ∀ {Pper : ℝ}, 31 ≤ Pper →
      ∀ {s : StepScales n} {β : ℝ} {b S : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
        {κ : ℕ → Lattice → ℝ} {Cf : ℕ → Lattice → Lattice → ℝ}
        {J k j : ℕ} {T : ℕ → ℕ} [∀ i, NeZero (T i)],
      B₁ ≤ S j →
      LiftRegularHistory (L := L) K H P Dlog A M₀ β Pper s b S Y T T J k →
      LocMarginAt L s.N k j (T 0) (T 0) (S k) Pper →
      ∀ D : ℕ → LiftStepData n L,
      LiftProductFamily D K φ Ag F σ A d c C Jorder k Cjet b κ Cf →
      ∀ i < k, LiftStepMajorized (rectChain T T) (ordinaryGrid φ L) i
        ((D i).kernel (rectChain T T) i) ρ H' := by
  obtain ⟨T₀,hT,hperiod⟩ := period_size n L hL M₀ hM.le
  let B₁ := 2 + T₀ + increment n L + 3*M₀ + max 0 bg
  have hinc : 0 ≤ increment n L := le_max_left _ _
  refine ⟨B₁, by dsimp [B₁]; linarith [le_max_left 0 bg], ?_⟩
  intro Pper hPper s β b S Y κ Cf J k j T _ hB hist hmar D hD i hi
  have hbig : 2 + T₀ + increment n L + 3*M₀ + max 0 bg ≤ S j := hB
  have hj := hmar.1.le
  have sc := scaleBounds hn hL hH hist.1 hmar.2.1 (by linarith [le_max_left 0 bg] : 1 ≤ S j)
  have hc : (rectChain T T).IsCompatible (fun _ => ordinaryGrid φ L) J := by
    rw [← hr.2.1]
    exact hist.2.1.compatible
  have hsize : Real.log (b i)^30 ≤ (T i : ℝ) := by
    apply (hperiod j k β b S sc hj (by linarith [le_max_left 0 bg]) Pper hPper
      hmar.2.2.2.2 i hi.le).trans
    have hside := rectangular_side hc i (by have := hist.2.2.2.2.1; omega)
    obtain ⟨u,hu⟩ := hmar.2.2.1
    have hmul : L^i * T i = L^i * (L^(j-i)*u) := by
      rw [← hside,hu,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : i ≤ j)]
    have htu := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) hmul
    exact_mod_cast Nat.le_of_dvd (NeZero.pos (T i)) ⟨u,htu⟩
  obtain ⟨hm,hord,hupper,hloc,hspec⟩ := hD i hi
  obtain ⟨hR,hlev,hb,hbn,_,_⟩ := hm
  have hgrid : (D i).grid = ordinaryGrid φ L := by rw [LiftStepData.grid,hR,hlev,hr.2.1]
  have hpatch : LiftPatchPeriod (D i) (rectChain T T) i := by
    refine ⟨by rw [hgrid]; exact hc i (by have := hist.2.2.2.2.1; omega), ?_⟩
    rw [hb]
    intro z hz hpz
    exact hsize.trans (DriftMapFold.square_long (T i) z hz hpz)
  have hratio := sc.ratio hM.le (by linarith [le_max_left 0 bg]) (show i < j by omega)
  have hbg : bg ≤ (D i).strength := by
    rw [hb]
    linarith [sc.b_lower (show i ≤ j by omega),le_max_right 0 bg]
  have h := hGrad (D i) hbg hord hupper hloc hspec
    (by rw [hb,hbn]; exact hratio.1) (by rw [hb,hbn]; exact hratio.2)
    (rectChain T T) i hpatch
  rwa [hgrid] at h

end SigmaModel.FieldLiftLocalAux
