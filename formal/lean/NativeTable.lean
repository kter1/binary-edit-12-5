import Validate
namespace Edit12.Engine
set_option maxHeartbeats 0
theorem all_words_checked : coverage = true := by native_decide
#print axioms all_words_checked
theorem all_rows_checked : tableOK = true := by native_decide
#print axioms all_rows_checked
end Edit12.Engine
