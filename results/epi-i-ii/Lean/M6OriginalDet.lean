import M6OriginalFastSites
import M6TriangleByBits
import M6MarkedMatrix
namespace PaperOneDirectM6
open PaperOneM6 PaperI.M6F17
theorem realA_det_ne_zero : realA.det ≠ 0 :=
  determinant_of_words realA (fun i => (originalWords i).symm.trans (actualRowEncoding i))
end PaperOneDirectM6
