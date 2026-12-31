module

public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Proofs.Ends.Geometry
import SigmaModel.Proofs.Stiff.ChainConditional
import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
import SigmaModel.Proofs.Stiff.TerminalInput.Increment
import SigmaModel.Proofs.Compact.PassExtension.Locality
import SigmaModel.Proofs.Stiff.HistoryInput.Geometry

/-!
# The centre assignments in CalResidualAgreement

P2:L4693–4697. Keep the same free spins and fill the exterior with the centre field of each output.
-/

public section

open SigmaModel.Compact SigmaModel.Cal SigmaModel.Hist

namespace SigmaModel.CalResidualAgreement

variable {g : Grid} {n : ℕ}

@[expose] def centreFill (B : Finset g.Y) (S : Config g.X n) (u : Config (freeSites g B) n) :
    Config g.X n := pinnedFill B u (fun x => S x.val)

theorem mem_free {B : Finset g.Y} {x : g.X} : x ∈ freeSites g B ↔ g.index x ∈ B := by
  simp [freeSites]

theorem fill_of_mem {B : Finset g.Y} {x : g.X} (hx : g.index x ∈ B) (S : Config g.X n)
    (u : Config (freeSites g B) n) : centreFill B S u x = u ⟨x, mem_free.mpr hx⟩ := by
  simp [centreFill, pinnedFill, mem_free.mpr hx]

theorem fill_of_notMem {B : Finset g.Y} {x : g.X} (hx : g.index x ∉ B) (S : Config g.X n)
    (u : Config (freeSites g B) n) : centreFill B S u x = S x := by
  simp [centreFill, pinnedFill, mem_free.not.mpr hx]

theorem centres_agree {S : Config g.Y n → Config g.X n} {τ : ℝ} {j radius : ℕ}
    (hS : g.LocalCentres τ j S) {A : Finset g.Y} {V V' : Config g.Y n}
    (hVV' : ∀ y ∈ Compact.neighbourhood A radius, V y = V' y)
    {x : g.X} {k : ℕ} (hx : g.index x ∈ Compact.neighbourhood A k)
    (hk : k + 2 * j ≤ radius) : S V x = S V' x := by
  refine hS.2.1 V V' x fun y hy => hVV' y (Compact.nbhd_mono hk (Compact.nbhd_of_dist hx ?_))
  rw [Bg.PathGeometry.dist_comm]
  exact ChainConditional.siteDist_le_of_mem_ball hy

theorem fills_agree {B N : Finset g.Y} {S S' : Config g.X n}
    (hS : ∀ x, g.index x ∈ N → S x = S' x) (u : Config (freeSites g B) n) :
    ∀ x, g.index x ∈ N → centreFill B S u x = centreFill B S' u x := by
  intro x hx
  by_cases hb : g.index x ∈ B
  · rw [fill_of_mem hb, fill_of_mem hb]
  · rw [fill_of_notMem hb, fill_of_notMem hb, hS x hx]

private theorem fine_neighbourhood {B : Finset g.Y} (hg : g.Legal) {l : ℕ} {x : g.X}
    (hx : x ∈ Compact.neighbourhood (freeSites g B) l) :
    g.index x ∈ Compact.neighbourhood B l := by
  obtain ⟨y, hy, hxy⟩ := Compact.mem_nbhd.mp hx
  exact Compact.mem_nbhd.mpr ⟨_, mem_free.mp hy,
    (CompactMinimumComparison.index_dist_le g hg x y).trans hxy⟩

theorem energy_increment {φ : ℝ → ℝ} {τ η : ℝ} {t : Tests} {s₀ : ℕ}
    {U : Config g.X n → ℝ} (hg : g.Legal) (hU : IncrementMatch true τ 1 η s₀ U U)
    {B : Finset g.Y} {l : ℕ} (hl : s₀ ≤ l) {S S' : Config g.X n} {V V' : Config g.Y n}
    (hV : ∀ y ∈ B, V y = V' y)
    (hS : ∀ x, g.index x ∈ Compact.neighbourhood B l → S x = S' x)
    (u v : Config (freeSites g B) n) :
    let q := centreFill B S u
    let p := centreFill B S v
    let q' := centreFill B S' u
    let p' := centreFill B S' v
    let U₀ := fun q => U q + g.Wzero φ q V + t.Dres q S
    let U₁ := fun q => U q + g.Wzero φ q V' + t.Dres q S'
    q ∈ chart τ → p ∈ chart τ → q' ∈ chart τ → p' ∈ chart τ →
    |(U₀ q - U₀ p) - (U₁ q' - U₁ p')| ≤ (freeSites g B).card * Real.exp (-η * l) := by
  intro q p q' p' U₀ U₁ hq hp hq' hp'
  have hsub : B ⊆ Compact.neighbourhood B l :=
    fun x hx => Compact.mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩
  have hout (x : g.X) (hx : x ∉ freeSites g B) : p x = q x ∧ p' x = q' x := by
    have h := mem_free.not.mp hx
    simp only [p, q, p', q', fill_of_notMem h, and_self]
  have hu := TerminalHistoryInput.incrementMatch_identity hU (freeSites g B) hl
    hp hq hp' hq' (fun x hx => (hout x hx).1) (fun x hx => (hout x hx).2)
    (fun x hx => fills_agree hS v x (fine_neighbourhood hg hx))
    (fun x hx => fills_agree hS u x (fine_neighbourhood hg hx))
  have hw : (g.Wzero φ q V - g.Wzero φ p V) -
      (g.Wzero φ q' V' - g.Wzero φ p' V') = 0 := by
    unfold Grid.Wzero
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y ∈ B
    · have hmean (w : Config (freeSites g B) n) :
          g.mean φ (centreFill B S w) y = g.mean φ (centreFill B S' w) y :=
        CompactPass.mean_agree φ y _ _ (fun x hx => by rw [fill_of_mem (hx ▸ hy),
          fill_of_mem (hx ▸ hy)])
      simp only [Grid.noiseChord, q, p, q', p', hmean u, hmean v, hV y hy, sub_self]
    · have hmean (s : Config g.X n) :
          g.mean φ (centreFill B s u) y = g.mean φ (centreFill B s v) y :=
        CompactPass.mean_agree φ y _ _ (fun x hx => by rw [fill_of_notMem (hx ▸ hy),
          fill_of_notMem (hx ▸ hy)])
      simp only [Grid.noiseChord, q, p, q', p', hmean S, hmean S', sub_self]
  have hd : (t.Dres q S - t.Dres p S) - (t.Dres q' S' - t.Dres p' S') = 0 := by
    unfold Tests.Dres
    rw [← mul_sub, ← mul_sub, ← mul_sub]
    simp only [← Finset.sum_sub_distrib]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
    by_cases hx : g.index x ∈ B
    · simp only [residualChord, q, p, q', p', fill_of_mem hx, hS x (hsub hx), sub_self]
    · simp only [residualChord, q, p, q', p', fill_of_notMem hx, sub_self]
  have he : (U₀ q - U₀ p) - (U₁ q' - U₁ p') = (U q - U p) - (U q' - U p') := by
    dsimp only [U₀, U₁]
    linarith
  rw [he]
  simpa only [one_mul] using hu

end SigmaModel.CalResidualAgreement
