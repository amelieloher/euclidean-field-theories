module

public import YMFlow.M1.Proofs.Mixed.LogProd
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart07

@[expose] public section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Mixed

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

theorem list_prod_single {ι M : Type*} [Monoid M] (f : ι → M) (i0 : ι) :
    ∀ l : List ι, l.Nodup → i0 ∈ l → (∀ i, i ≠ i0 → f i = 1) → (l.map f).prod = f i0
  | [], _, h, _ => by simp at h
  | a :: l, hnd, h, hf => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with rfl | h'
    · have : (l.map f).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact hf i (fun e => hnd.1 (e ▸ hi))
      simp [this]
    · have hne : a ≠ i0 := fun e => hnd.1 (e ▸ h')
      simp [hf a hne, list_prod_single f i0 l hnd.2 h' hf]

theorem Psu_single {k : ℕ} (Y : Fin k → Lie N) (s : Fin k → ℝ) (i0 : Fin k)
    (h : ∀ i, i ≠ i0 → Y i = 0) : Lib.SUChart.Psu Y s = expSU (s i0 • Y i0) := by
  unfold Lib.SUChart.Psu
  rw [List.ofFn_eq_map]
  have := list_prod_single (fun i : Fin k => expSU (s (Fin.rev i) • Y (Fin.rev i))) (Fin.rev i0)
    (List.finRange k) (List.nodup_finRange k) (List.mem_finRange _) (fun i hi => by
      have : Fin.rev i ≠ i0 := fun e => hi (by rw [← e, Fin.rev_rev])
      simp [h _ this, Lib.SUChart.expSU_zero'])
  simpa using this

theorem Psu_zero_fields {k : ℕ} (Y : Fin k → Lie N) (s : Fin k → ℝ) (h : ∀ i, Y i = 0) :
    Lib.SUChart.Psu Y s = 1 := by
  unfold Lib.SUChart.Psu
  apply List.prod_eq_one
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  simp [h, Lib.SUChart.expSU_zero']

theorem Psu_zero {k : ℕ} (Y : Fin k → Lie N) : Lib.SUChart.Psu Y 0 = 1 := by
  apply Subtype.ext
  rw [Lib.SUChart.coe_Psu, Lib.SUChart.PM_zero]
  rfl

theorem logProd_zero {k : ℕ} (Y : Fin k → Lie N) :
    _root_.YMFlow.Mixed.logProd Y 0 = 0 := by
  rw [logProd_eq, Psu_zero, Lib.SUChart.logSU_one]

end YMFlow.M1.Mixed
